import GrammarEntryRenewal
import HashBoundarySource
import GrammarEntryOrigin
open L4YAML.Tests.Guards.GrammarLicensedDispatch (SimpleOrdinary)
open L4YAML L4YAML.Surface L4YAML.Scanner L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.Serialization.SerializationWellFormed (Event)
open L4YAML.Proofs.SurfaceSpan
open L4YAML.Tests.Guards.GrammarBlockOwnerPlan
open L4YAML.Tests.Guards.GrammarBlockOwnerLicense
open L4YAML.Tests.Guards.GrammarOwnedColonGrammar
open L4YAML.Tests.Guards.GrammarOuterTrailing
open L4YAML.Tests.Guards.GrammarLicensedExecution
open L4YAML.Tests.Guards.HashBoundarySource L4YAML.Tests.Guards.GrammarEntryOrigin
open L4YAML.Proofs.CouplingBridge
open L4YAML.Tests.Guards.GrammarBlockPlainOwnerStop (white_line_prefix)
namespace L4YAML.Tests.Guards.GrammarLayoutSchedule

/-- none: a real source producer arms the key; some a: a completed
    scalar/property/collection at a requires a subsequent physical break.
    The end-of-input arm cannot begin a further productive source entry. -/
def Ready (m : Option SurfPos) (q : SurfPos) : Prop :=
  m=none ∨ (∃ a, m=some a ∧ BreakBetween a q) ∨ q.chars=[]

lemma ready_seed (q : SurfPos) : Ready none q := .inl rfl
lemma ready_suffix {m : Option SurfPos} {q r : SurfPos} (h : Ready m q)
    (hs : r.chars <:+ q.chars) : Ready m r := by
  rcases h with hn|⟨a,ha,hb⟩|he
  · exact .inl hn
  · exact .inr (.inl ⟨a,ha,breakBetween_extend_right hs hb⟩)
  · exact .inr (.inr (by have hlen := hs.length_le; rw [he] at hlen; exact List.length_eq_zero_iff.mp (by simp_all)))

lemma ready_comments {q r : SurfPos} (hc : SSLComments q r) (hcol : 0<q.col) :
    Ready (some q) r := by
  rcases sslComments_inline_or_breakOrEnd hc with ⟨_,hz⟩|hb|he
  · omega
  · exact .inr (.inl ⟨q,rfl,hb⟩)
  · exact .inr (.inr he)

/-- Each flow value carries the actual owner whose native state grants
its floor. A simple token does not create an active collection. -/
inductive ValueOrdinary (A : Warrant) : SurfPos → SurfPos → Prop where
  | tag {o q r} : A o → Custody o q → SCNsTagProperty q r → TagStop r → ValueOrdinary A q r
  | anchor {o q r} : A o → Custody o q → SCNsAnchorProperty q r → ValueOrdinary A q r
  | alias {o q r} : A o → Custody o q → SCNsAliasNode q r → TrailingEnd r → ValueOrdinary A q r
  | single {o q r} : A o → Custody o q → SCSingleQuoted o.floor .flowOut q r →
      NotQuote r → TrailingEnd r → ValueOrdinary A q r
  | double {o q r} : A o → Custody o q → SCDoubleQuoted o.floor .flowOut q r →
      TrailingEnd r → ValueOrdinary A q r
  | seq {o q r ev} : A o → Custody o q → TFlowSequence o.floor .flowOut q r ev →
      SafeEnd r → TrailingEnd r → ValueOrdinary A q r
  | map {o q r ev} : A o → Custody o q → TFlowMapping o.floor .flowOut q r ev →
      SafeEnd r → TrailingEnd r → ValueOrdinary A q r

lemma ValueOrdinary.source {A : Warrant} {q r : SurfPos} (h : ValueOrdinary A q r) : Ordinary q r := by
  cases h with
  | tag _ _ h hs => exact .tag h hs
  | anchor _ _ h => exact .anchor h
  | alias _ _ h ht => exact .alias h ht
  | single _ _ h hn ht => exact (.singleQuote h hn ht)
  | double _ _ h ht => exact (.doubleQuote h ht)
  | seq _ _ h hs ht => exact .flowSeq h rfl hs ht
  | map _ _ h hs ht => exact .flowMap h rfl hs ht


/-- A mapping entry either opens the original owner's collection, or
is a later entry bearing that production's exact colon restriction. -/
inductive MapOrigin (A : Warrant) (q : SurfPos) : Prop where
  | first {o : Owner} : A o → Custody o q → MapOrigin A q
  | later : LaterColonOk q → MapOrigin A q

lemma first_map_custody {o : Owner} {n m : Nat} {c : YamlContext}
    {q r f a : SurfPos} {ev : List Event}
    (ho : o.floor=n) (hstart : OwnerStart o q)
    (hp : TOpt (TSeq (Lift (SSeparate n c)) (TCNsProperties n c)) q r ev)
    (hc : SSLComments r f) (hi : SIndent m f a) (hn : n≤m) :
    Custody o a := by
  have hs : SSeparate n .flowOut r a :=
    SSeparateLines.commented _ _ _ _ hc (white_line_prefix hi (.nil _) hn)
  cases hp with
  | none => exact custody_step (custody_start hstart) (by rw [ho]; exact .sep hs)
  | some _ _ _ h =>
    cases h with
    | mk _ _ _ _ _ hsep hprops =>
      exact custody_step (custody_step (custody_start hstart) (by rw [ho]; exact .sep hsep.1))
        (by rw [ho]; exact .propertiesSep hprops hs)

lemma compact_map_custody {o : Owner} {a q : SurfPos} {m : Nat}
    (hstart : OwnerStart o a) (hi : SIndent m a q) : Custody o q := by
  cases hi with
  | zero => exact custody_start hstart
  | succ n cs col q h =>
    exact custody_step (custody_start hstart) (.sep (c:=.flowOut)
      (SSeparateLines.inline _ _ _ (.whites _ _ (.mk _ _ _ (.space _ _) (SIndent_gives_GStar_SSWhite h)))))

/-- Exact origin of the stream-level tab guard and the final separator.
The guard's start can precede a property run, whereas the separator
starts after that run. Both are suffixes of the original owner custody. -/
def TopOrigin (o : Owner) (q : SurfPos) : Prop :=
  ∃ a start gap c, Custody o a ∧ start.chars <:+ a.chars ∧
    gap.chars <:+ start.chars ∧ SSeparate o.floor c gap q ∧
    TopTabOk o.floor start q

lemma top_origin_direct {o : Owner} {q r : SurfPos} {c : YamlContext}
    (hcu : Custody o q) (hsep : SSeparate o.floor c q r)
    (ht : TopTabOk o.floor q r) : TopOrigin o r :=
  ⟨q,q,q,c,hcu,List.suffix_rfl,List.suffix_rfl,hsep,ht⟩

lemma top_origin_props {o : Owner} {q b r : SurfPos} {c : YamlContext} {ev : List Event}
    (hcu : Custody o q) (hp : TCNsProperties o.floor c q b ev)
    (hs : SSeparate o.floor c b r) (ht : TopTabOk o.floor b r) :
    TopOrigin o r :=
  ⟨q,b,b,c,hcu,tprops_suffix hp,List.suffix_rfl,hs,ht⟩

lemma top_origin_scalar {o : Owner} {n : Nat} {c : YamlContext} {q b r : SurfPos} {ev : List Event}
    (ho : o.floor=n) (hcu : Custody o q)
    (hs : SSeparate n c q b)
    (hp : TOpt (TSeq (TCNsProperties n c) (Lift (SSeparate n c))) b r ev)
    (ht : TopTabOk n q r) : TopOrigin o r := by
  cases hp with
  | none => exact top_origin_direct hcu (by rwa [ho]) (by rwa [ho])
  | some _ _ _ h =>
    cases h with
    | mk _ _ _ _ _ hp hsep =>
      exact ⟨q,q,_,c,hcu,List.suffix_rfl,(tprops_suffix hp).trans (sSeparate_suffix hs),
        by rw [ho]; exact hsep.1,by rwa [ho]⟩
/-- The value marker owns its real earlier question and the complete
original key body, rather than merely sharing its indentation. -/
def ExplicitColonLink (A : Warrant) (colon : SurfPos) : Prop :=
  ∃ key a b ev, A (.explicitKey key) ∧ GLit '?' key a ∧
    TBlockIndented key.col .blockOut a b ev ∧ SIndent key.col b colon ∧
    key.col=colon.col

/-- The original owner-licensed source program augmented with one exact
    entry-renewal phase. This phase is not an independent guess about the
    scanner: every entry is required to follow a producer or a break. -/
inductive Schedule : Warrant → Warrant → Option SurfPos → Option SurfPos → SurfPos → SurfPos → Prop where
  | nil {A m q} : Schedule A A m m q q
  | trivia {A m q r} : r.chars <:+ q.chars → skipSep q=skipSep r → Schedule A A m m q r
  | ordinary {A m q r} : ValueOrdinary A q r → HashBoundary r → Schedule A A m (some r) q r
  | nodePlain {A m o q r e} : A o → Custody o q → SNsPlainMultiLine o.floor .flowOut q r →
      SSLComments r e → OwnerFollow o.floor e → TopOrigin o q → Schedule A A m (some r) q r
  | literal {A m o q r} : A o → Custody o q → SCLLiteral o.floor q r →
      BlockScalarEnd (SCLLiteral o.floor) o.floor q r → TopOrigin o q → Schedule A A m none q r
  | folded {A m o q r} : A o → Custody o q → SCLFolded o.floor q r →
      BlockScalarEnd (SCLFolded o.floor) o.floor q r → TopOrigin o q → Schedule A A m none q r
  | dash {A m a q r} : EntryOrigin A a q → Ready m q → GLit '-' q r → blankHead r.chars=true →
      Schedule A (add A (.sequence q)) m none a r
  | question {A m a q r} : EntryOrigin A a q → Ready m q → GLit '?' q r → BlockQuestionAt r →
      Schedule A (add A (.explicitKey q)) m none a r
  | explicitColon {A m a q r} : EntryOrigin A a q → Ready m q → GLit ':' q r → colonAt q=true → NoTabAt r → ExplicitColonLink A q →
      Schedule A (add A (.explicitValue q)) m none a r
  | implicitPair {A m a key q r ev} : EntryOrigin A a key → Ready m key → TImplicitKey key q ev → colonAt q=true →
      Licensed A A key q → GLit ':' q r →
      Schedule A (add A (.implicitValue key q)) m none a r
  | emptyColon {A m a q r} : EntryOrigin A a q → Ready m q → GLit ':' q r → colonAt q=true → MapOrigin A q →
      Schedule A (add A (.emptyValue q)) m none a r
  | append {A B C m n k q r f} : Schedule A B m n q r → Schedule B C n k r f → Schedule A C m k q f
  | release {A B C m n q r} : Schedule A B m n q r → (∀ o, C o → B o) → Schedule A C m n q r

abbrev Local (A : Warrant) := Schedule A A
abbrev Completed (A : Warrant) (m : Option SurfPos) (q r : SurfPos) :=
  ∃ n, Local A m n q r ∧ Ready n r

lemma erase {A B : Warrant} {m n : Option SurfPos} {q r : SurfPos} (h : Schedule A B m n q r) : Licensed A B q r := by
  induction h with
  | nil => exact .nil
  | trivia hs he => exact .trivia hs he
  | ordinary h _ => exact .ordinary h.source
  | nodePlain ha hc hp hcom hfollow _ => exact .nodePlain ha hc hp hcom hfollow
  | literal ha hc hl he _ => exact .literal ha hc hl he
  | folded ha hc hl he _ => exact .folded ha hc hl he
  | dash hor _ hl hb => exact .append (.trivia hor.suffix hor.skip) (.dash hl hb)
  | question hor _ hl hb => exact .append (.trivia hor.suffix hor.skip) (.question hl hb)
  | explicitColon hor _ hl hb _ _ => exact .append (.trivia hor.suffix hor.skip) (.explicitColon hl hb)
  | implicitPair hor _ hk hc hplan hl => exact .append (.trivia hor.suffix hor.skip) (.implicitPair hk hc hplan hl)
  | emptyColon hor _ hl hb _ => exact .append (.trivia hor.suffix hor.skip) (.emptyColon hl hb)
  | append _ _ ih1 ih2 => exact .append ih1 ih2
  | release _ hr ih => exact .release ih hr

lemma use {A : Warrant} {o : Owner} {m n : Option SurfPos} {q r f : SurfPos}
    (h : Schedule A (add A o) m none q r) (ht : Local (add A o) none n r f) :
    Local A m n q f := .release (.append h ht) (fun _ ho => .inl ho)

lemma sep' {A : Warrant} {m : Option SurfPos} {n : Nat} {c : YamlContext} {q r : SurfPos}
    (h : SSeparate n c q r) : Local A m m q r := .trivia (sSeparate_suffix h) (sep_skip h)
lemma indent' {A : Warrant} {m : Option SurfPos} {n : Nat} {q r : SurfPos}
    (h : SIndent n q r) : Local A m m q r := .trivia (sIndent_suffix h) (sindent_skip h)
lemma comments' {A : Warrant} {m : Option SurfPos} {q r : SurfPos}
    (h : SSLComments q r) : Local A m m q r := .trivia (sslComments_suffix h) (sslComments_skip h)

lemma properties' {A : Warrant} {m : Option SurfPos} {o : Owner} {n : Nat} {c : YamlContext} {q r : SurfPos} {ev : List Event}
    (h : TCNsProperties n c q r ev) (ho : o.floor=n) (hcu : Custody o q) (hperm : A o) (he : SafeEnd r) (hb : HashBoundary r) : Local A m (some r) q r ∧ 0<r.col := by
  cases h with
  | tagFirst _ _ _ _ _ ht hh =>
    cases hh with
    | none =>
      exact ⟨.ordinary (.tag hperm hcu ht.1 (safeTag ht.1 he)) hb,by have := L4YAML.Proofs.StreamAccum.tagProperty_col_lt ht.1; omega⟩
    | some _ _ _ hh =>
      cases hh with
      | mk _ _ _ _ _ hs ha =>
        exact ⟨.append (.ordinary (.tag hperm hcu ht.1 (safeTag ht.1 (safeSep hs.1))) (hash_sep hs.1))
          (.append (sep' hs.1) (.ordinary (.anchor hperm (custody_step hcu (by rw [ho]; exact .propertiesSep (TCNsProperties.tagFirst (c:=c) _ _ _ _ _ ht (.none _)) hs.1)) ha.1) hb)),
          by have := L4YAML.Proofs.StreamAccum.anchorProperty_col_lt ha.1; omega⟩
  | anchorFirst _ _ _ _ _ ha hh =>
    cases hh with
    | none => exact ⟨.ordinary (.anchor hperm hcu ha.1) hb,by have := L4YAML.Proofs.StreamAccum.anchorProperty_col_lt ha.1; omega⟩
    | some _ _ _ hh =>
      cases hh with
      | mk _ _ _ _ _ hs ht =>
        exact ⟨.append (.ordinary (.anchor hperm hcu ha.1) (hash_sep hs.1)) (.append (sep' hs.1)
          (.ordinary (.tag hperm (custody_step hcu (by rw [ho]; exact .propertiesSep (TCNsProperties.anchorFirst (c:=c) _ _ _ _ _ ha (.none _)) hs.1)) ht.1 (safeTag ht.1 he)) hb)),
          by have := L4YAML.Proofs.StreamAccum.tagProperty_col_lt ht.1; omega⟩

lemma sepProps_comments' {A : Warrant} {m : Option SurfPos} {o : Owner} {n : Nat} {c : YamlContext} {q r f : SurfPos} {ev : List Event}
    (h : TOpt (TSeq (Lift (SSeparate n c)) (TCNsProperties n c)) q r ev)
    (hc : SSLComments r f) (ho : o.floor=n) (hcu : Custody o q) (hperm : A o) (hr : Ready m q) : Completed A m q f := by
  cases h with
  | none => exact ⟨m,comments' hc,ready_suffix hr (sslComments_suffix hc)⟩
  | some _ _ _ h =>
    cases h with | mk _ _ _ _ _ hs hp =>
      obtain ⟨hprop,hcol⟩ := properties' (A:=A) (m:=m) hp ho (custody_step hcu (by rw [ho]; exact .sep hs.1)) hperm (safeComments hc) (hash_comments hc)
      exact ⟨_,.append (sep' hs.1) (.append hprop (comments' hc)),ready_comments hc hcol⟩

lemma propsSep' {A : Warrant} {m : Option SurfPos} {o : Owner} {n : Nat} {c : YamlContext} {q r : SurfPos} {ev : List Event}
    (h : TOpt (TSeq (TCNsProperties n c) (Lift (SSeparate n c))) q r ev) (ho : o.floor=n) (hcu : Custody o q) (hperm : A o) :
    ∃ k, Local A m k q r := by
  cases h with
  | none => exact ⟨m,.nil⟩
  | some _ _ _ h =>
    cases h with | mk _ _ _ _ _ hp hs =>
      exact ⟨_,.append (properties' hp ho hcu hperm (safeSep hs.1) (hash_sep hs.1)).1 (sep' hs.1)⟩

lemma content' {A : Warrant} {m : Option SurfPos} {o : Owner} {q r e : SurfPos} {ev : List Event}
    (h : TFlowContent o.floor .flowOut q r ev) (hcu : Custody o q) (ha : A o)
    (hc : SSLComments r e) (hf : OwnerFollow o.floor e) (htop : TopOrigin o q) : Local A m (some r) q r ∧ 0<r.col := by
  cases h with
  | plain _ _ _ _ h => exact ⟨.nodePlain ha hcu h hc hf htop,L4YAML.Proofs.StreamAccum.plainMultiLine_col_pos h⟩
  | flowSeq =>
    rename_i h
    refine ⟨.ordinary (.seq ha hcu h (safeComments hc) (sslcomments_trailing hc)) (hash_comments hc),?_⟩
    cases h <;> (have hh := glit_col (show GLit ']' _ r from by assumption); omega)
  | flowMap =>
    rename_i h
    refine ⟨.ordinary (.map ha hcu h (safeComments hc) (sslcomments_trailing hc)) (hash_comments hc),?_⟩
    cases h <;> (have hh := glit_col (show GLit '}' _ r from by assumption); omega)
  | singleQ _ _ _ _ h =>
    refine ⟨.ordinary (.single ha hcu h (safeSingle h (safeComments hc)) (sslcomments_trailing hc)) (hash_comments hc),?_⟩
    cases h; rename_i hclose; cases hclose; simp
  | doubleQ _ _ _ _ h =>
    refine ⟨.ordinary (.double ha hcu h (sslcomments_trailing hc)) (hash_comments hc),?_⟩
    cases h; rename_i hclose; cases hclose; simp

lemma value' {A : Warrant} {m : Option SurfPos} {o : Owner} {q r e : SurfPos} {ev : List Event}
    (h : TFlowNode o.floor .flowOut q r ev) (hcu : Custody o q) (ha : A o)
    (hc : SSLComments r e) (hf : OwnerFollow o.floor e) (htop : TopOrigin o q) : Local A m (some r) q r ∧ 0<r.col := by
  cases h with
  | alias _ _ _ _ _ h => exact ⟨.ordinary (.alias ha hcu h.1 (sslcomments_trailing hc)) (hash_comments hc),L4YAML.Proofs.StreamAccum.aliasNode_col_pos h.1⟩
  | content _ _ _ _ _ h => exact content' h hcu ha hc hf htop
  | propsContent _ _ _ _ _ _ _ _ hp hs htab h =>
    obtain ⟨hv,hcol⟩ := content' (A:=A) (m:=some _) h (custody_step hcu (.propertiesSep hp hs)) ha hc hf (top_origin_props hcu hp hs (htab rfl))
    exact ⟨.append (properties' hp rfl hcu ha (safeSep hs) (hash_sep hs)).1 (.append (sep' hs) hv),hcol⟩
  | propsEmpty _ _ _ _ _ hp => exact properties' hp rfl hcu ha (safeComments hc) (hash_comments hc)


lemma append_done {A : Warrant} {m n : Option SurfPos} {q r f : SurfPos}
    (h : Local A m n q r) (ht : Completed A n r f) : Completed A m q f := by
  obtain ⟨k,hp,hr⟩ := ht
  exact ⟨k,.append h hp,hr⟩

lemma use_done {A : Warrant} {o : Owner} {m : Option SurfPos} {q r f : SurfPos}
    (h : Schedule A (add A o) m none q r) (ht : Completed (add A o) none r f) :
    Completed A m q f := by
  obtain ⟨k,hp,hr⟩ := ht
  exact ⟨k,use h hp,hr⟩

lemma sequence_done {A : Warrant} {m : Option SurfPos} {q r f : SurfPos}
    (h : Completed A m q r) (ht : ∀ n, Ready n r → Completed A n r f) :
    Completed A m q f := by
  obtain ⟨k,hp,hr⟩ := h
  exact append_done hp (ht k hr)

mutual
theorem scheduled_node {A : Warrant} {n c q r ev} :
    TBlockNode n c q r ev → ∀ o : Owner, o.floor=n → OwnerStart o q → A o →
      OwnerFollow n r → ∀ m, Ready m q → Completed A m q r
  | .blockLiteral _ _ _ _ _ _ _ hs hp htab hl he, o, ho, hstart, hperm, hf, m, hr => by
    obtain ⟨k,hprops⟩ := propsSep' (A:=A) (m:=m) hp ho (custody_step (custody_start hstart) (by rw [ho]; exact .sep hs)) hperm
    exact ⟨none,.append (sep' hs) (.append hprops (.literal hperm
      (custody_optProps ho (custody_step (custody_start hstart) (by rw [ho]; exact .sep hs)) hp)
      (by rw [ho]; exact hl) (by rw [ho]; exact he) (top_origin_scalar ho (custody_start hstart) hs hp htab))),ready_seed _⟩
  | .blockFolded _ _ _ _ _ _ _ hs hp htab hl he, o, ho, hstart, hperm, hf, m, hr => by
    obtain ⟨k,hprops⟩ := propsSep' (A:=A) (m:=m) hp ho (custody_step (custody_start hstart) (by rw [ho]; exact .sep hs)) hperm
    exact ⟨none,.append (sep' hs) (.append hprops (.folded hperm
      (custody_optProps ho (custody_step (custody_start hstart) (by rw [ho]; exact .sep hs)) hp)
      (by rw [ho]; exact hl) (by rw [ho]; exact he) (top_origin_scalar ho (custody_start hstart) hs hp htab))),ready_seed _⟩
  | .blockSeq _ _ n' _ _ _ _ _ _ hp hc he, o, ho, hstart, hperm, hf, m, hr =>
    sequence_done (sepProps_comments' hp hc ho (custody_start hstart) hperm hr) (fun k hready =>
      scheduled_seq he (sslcomments_atLine hc) (follow_mono hf (floor_seq_le n n' c)) k hready)
  | .blockMap _ _ n' _ _ _ _ _ _ hp hc he, o, ho, hstart, hperm, hf, m, hr =>
    sequence_done (sepProps_comments' hp hc ho (custody_start hstart) hperm hr) (fun k hready =>
      scheduled_map he (sslcomments_atLine hc) (fun _ hi => .first hperm (first_map_custody ho hstart hp hc hi (by omega))) (follow_mono hf (by omega)) k hready)
  | .flowInBlock _ _ _ _ _ _ _ hs htab hn hc, o, ho, hstart, hperm, hf, m, hr => by
    obtain ⟨hval,hcol⟩ := value' (A:=A) (m:=m) (o:=o) (by rw [ho]; exact hn)
      (custody_step (custody_start hstart) (by rw [ho]; exact .sep hs)) hperm hc (by rw [ho]; exact hf) (top_origin_direct (custody_start hstart) (by rwa [ho]) (by rwa [ho]))
    exact ⟨_,.append (sep' hs) (.append hval (comments' hc)),ready_comments hc hcol⟩
  | .emptyNode _ _ _ _ hc, o, ho, hstart, hperm, hf, m, hr =>
    ⟨m,comments' hc,ready_suffix hr (sslComments_suffix hc)⟩

theorem scheduled_indented {A : Warrant} {n c q r ev} :
    TBlockIndented n c q r ev → ∀ o : Owner, o.floor=n+1 → OwnerStart o q → CompactOwner o → A o →
      q.col=n+1 → OwnerFollow (n+1) r → ∀ m, Ready m q → Completed A m q r
  | .compactSeq _ _ n' _ _ _ _ hi he, o, ho, hstart, hcompact, hperm, hq, hf, m, hr =>
    scheduled_compactSeq he (.compact hperm hstart hcompact hi) (by rw [sindent_col hi,hq])
      (follow_mono hf (by omega)) m (ready_suffix hr (sIndent_suffix hi))
  | .compactMap _ _ n' _ _ _ _ hi he, o, ho, hstart, hcompact, hperm, hq, hf, m, hr =>
    scheduled_compactMap he (.compact hperm hstart hcompact hi) (.first hperm (compact_map_custody hstart hi)) (by rw [sindent_col hi,hq])
      (follow_mono hf (by omega)) m (ready_suffix hr (sIndent_suffix hi))
  | .node _ _ _ _ _ hn, o, ho, hstart, hcompact, hperm, hq, hf, m, hr =>
    scheduled_node hn o ho hstart hperm hf m hr
  | .empty _ _ _ _ hc, o, ho, hstart, hcompact, hperm, hq, hf, m, hr =>
    ⟨m,comments' hc,ready_suffix hr (sslComments_suffix hc)⟩

theorem scheduled_seq {A : Warrant} {n q r ev} :
    TBlockSeqEntries n q r ev → AtLine q → OwnerFollow (n+1) r →
      ∀ m, Ready m q → Completed A m q r
  | .single _ _ s₁ s₂ _ _ _ hi hl hn he, hq, hf, m, hr => by
    have hs₁ : s₁.col=n := actual_indent_col hi hq (by cases hl; simp)
    have hs₂ : s₂.col=n+1 := by cases hl; simp_all
    exact use_done (.dash (.line hq hi) (ready_suffix hr (sIndent_suffix hi)) hl (dash_blank hl hn he))
      (scheduled_indented he (.sequence s₁) (by simp [Owner.floor,hs₁]) (.sequence hl) (.sequence _) (.inr rfl) hs₂ hf none (ready_seed _))
  | .cons _ _ s₁ s₂ mid _ _ _ hi hl hn he ht, hq, hf, m, hr => by
    have hs₁ : s₁.col=n := actual_indent_col hi hq (by cases hl; simp)
    have hs₂ : s₂.col=n+1 := by cases hl; simp_all
    have hm := end_indented he
    exact sequence_done
      (use_done (.dash (.line hq hi) (ready_suffix hr (sIndent_suffix hi)) hl (dash_blank hl hn he))
        (scheduled_indented he (.sequence s₁) (by simp [Owner.floor,hs₁]) (.sequence hl) (.sequence _) (.inr rfl) hs₂ (seq_next_follow ht hm) none (ready_seed _)))
      (fun k hready => scheduled_seq ht hm hf k hready)

theorem scheduled_mapEntry {A : Warrant} {n a q r ev} :
    TBlockMapEntry n q r ev → EntryOrigin A a q → MapOrigin A q → q.col=n → OwnerFollow (n+1) r →
      ∀ m, Ready m q → Completed A m a r
  | .explicit _ _ s₁ s₂ s₃ s₄ _ _ _ hl hq hk hi hc hb hv, hor, hmap, hcol, hf, m, hr => by
    have hs₁ : s₁.col=n+1 := by cases hl; simp_all
    have hs₂ := end_indented hk
    have hs₃ : s₃.col=n := actual_indent_col hi hs₂ (by cases hc; simp)
    have hs₄ : s₄.col=n+1 := by cases hc; simp_all
    have hstop := next_colon hi hc hs₂
    have hvcol := colonAt_iff.mpr (colon_ind_blank hc hb)
    exact use_done (.question hor hr hl hq)
      (sequence_done (scheduled_indented hk (.explicitKey q) (by simp [Owner.floor,hcol]) (.explicitKey hl) (.explicitKey _) (.inr rfl) hs₁ hstop none (ready_seed _))
        (fun k hready => use_done (.explicitColon (.line hs₂ hi) (ready_suffix hready (sIndent_suffix hi)) hc hvcol hb.1
          ⟨q,s₁,s₂,_,.inr rfl,hl,by rwa [hcol],by rwa [hcol],hcol.trans hs₃.symm⟩)
          (scheduled_indented hv (.explicitValue s₃) (by simp [Owner.floor,hs₃]) (.explicitValue hc) (.explicitValue _) (.inr rfl) hs₄ hf none (ready_seed _))))
  | .explicitEmpty _ _ s₁ _ _ hl hq hk, hor, hmap, hcol, hf, m, hr => by
    have hs₁ : s₁.col=n+1 := by cases hl; simp_all
    exact use_done (.question hor hr hl hq)
      (scheduled_indented hk (.explicitKey q) (by simp [Owner.floor,hcol]) (.explicitKey hl) (.explicitKey _) (.inr rfl) hs₁ hf none (ready_seed _))
  | .implicitKeyNode _ _ s₁ s₂ _ _ _ hk hl hn, hor, hmap, hcol, hf, m, hr => by
    have hc := colonAt_iff.mpr (colon_ind hl (node_sepHead hn (by cases hl; simp)))
    exact use_done (.implicitPair hor hr hk hc (implicit_key hk hc) hl)
      (scheduled_node hn (.implicitValue q s₁) (by simp [Owner.floor,hcol]) (.implicitValue hl (key_cle hk)) (.inr rfl) hf none (ready_seed _))
  | .implicitKeyEmpty _ _ s₁ s₂ _ _ hk hl hc, hor, hmap, hcol, hf, m, hr => by
    have hcol' := colonAt_iff.mpr (colon_ind hl (comments_sepHead hl hc))
    exact use_done (.implicitPair hor hr hk hcol' (implicit_key hk hcol') hl)
      ⟨none,comments' hc,ready_seed _⟩
  | .emptyKeyNode _ _ s₁ _ _ hl hn, hor, hmap, hcol, hf, m, hr => by
    have hc := colonAt_iff.mpr (colon_ind hl (node_sepHead hn (by cases hl; simp)))
    exact use_done (.emptyColon hor hr hl hc hmap)
      (scheduled_node hn (.emptyValue q) (by simp [Owner.floor,hcol]) (.emptyValue hl) (.inr rfl) hf none (ready_seed _))
  | .emptyKeyEmpty _ _ s₁ _ hl hc, hor, hmap, hcol, hf, m, hr =>
    use_done (.emptyColon hor hr hl (colonAt_iff.mpr (colon_ind hl (comments_sepHead hl hc))) hmap)
      ⟨none,comments' hc,ready_seed _⟩

theorem scheduled_map {A : Warrant} {n q r ev} :
    TBlockMapEntries n q r ev → AtLine q → (∀ a, SIndent n q a → MapOrigin A a) → OwnerFollow (n+1) r →
      ∀ m, Ready m q → Completed A m q r
  | .single _ _ s₁ _ _ hi he, hq, hmap, hf, m, hr =>
    scheduled_mapEntry he (.line hq hi) (hmap _ hi) (entry_col hi he hq) hf m
      (ready_suffix hr (sIndent_suffix hi))
  | .cons _ _ s₁ mid _ _ _ hi he hlater ht, hq, hmap, hf, m, hr =>
    sequence_done
      (scheduled_mapEntry he (.line hq hi) (hmap _ hi) (entry_col hi he hq) (map_next_follow ht (end_mapEntry he)) m (ready_suffix hr (sIndent_suffix hi)))
      (fun k hready => scheduled_map ht (end_mapEntry he) (fun a hi => .later (hlater a hi)) hf k hready)

theorem scheduled_compactSeq {A : Warrant} {n a q r ev} :
    TCompactSeq n q r ev → EntryOrigin A a q → q.col=n → OwnerFollow (n+1) r →
      ∀ m, Ready m q → Completed A m a r
  | .mk _ _ s₁ mid _ _ _ hl hn he ht, hor, hq, hf, m, hr => by
    have hs₁ : s₁.col=n+1 := by cases hl; simp_all
    exact sequence_done (use_done (.dash hor hr hl (dash_blank hl hn he))
      (scheduled_indented he (.sequence q) (by simp [Owner.floor,hq]) (.sequence hl) (.sequence _) (.inr rfl) hs₁
        (compactSeqTail_follow ht (end_indented he) hf) none (ready_seed _)))
      (fun k hready => scheduled_compactSeqTail ht (end_indented he) hf k hready)

theorem scheduled_compactSeqTail {A : Warrant} {n q r ev} :
    TCompactSeqTail n q r ev → AtLine q → OwnerFollow (n+1) r →
      ∀ m, Ready m q → Completed A m q r
  | .nil _ _, hq, hf, m, hr => ⟨m,.nil,hr⟩
  | .cons _ _ s₁ s₂ mid _ _ _ hi hl hn he ht, hq, hf, m, hr => by
    have hs₁ : s₁.col=n := actual_indent_col hi hq (by cases hl; simp)
    have hs₂ : s₂.col=n+1 := by cases hl; simp_all
    exact sequence_done
      (use_done (.dash (.line hq hi) (ready_suffix hr (sIndent_suffix hi)) hl (dash_blank hl hn he))
        (scheduled_indented he (.sequence s₁) (by simp [Owner.floor,hs₁]) (.sequence hl) (.sequence _) (.inr rfl) hs₂
          (compactSeqTail_follow ht (end_indented he) hf) none (ready_seed _)))
      (fun k hready => scheduled_compactSeqTail ht (end_indented he) hf k hready)

theorem scheduled_compactMap {A : Warrant} {n a q r ev} :
    TCompactMap n q r ev → EntryOrigin A a q → MapOrigin A q → q.col=n → OwnerFollow (n+1) r →
      ∀ m, Ready m q → Completed A m a r
  | .mk _ _ mid _ _ _ he ht, hor, hmap, hq, hf, m, hr =>
    sequence_done (scheduled_mapEntry he hor hmap hq (compactMapTail_follow ht (end_mapEntry he) hf) m hr)
      (fun k hready => scheduled_compactMapTail ht (end_mapEntry he) hf k hready)

theorem scheduled_compactMapTail {A : Warrant} {n q r ev} :
    TCompactMapTail n q r ev → AtLine q → OwnerFollow (n+1) r →
      ∀ m, Ready m q → Completed A m q r
  | .nil _ _, hq, hf, m, hr => ⟨m,.nil,hr⟩
  | .cons _ _ s₁ mid _ _ _ hi hlater he ht, hq, hf, m, hr =>
    sequence_done
      (scheduled_mapEntry he (.line hq hi) (.later hlater) (entry_col hi he hq) (compactMapTail_follow ht (end_mapEntry he) hf) m (ready_suffix hr (sIndent_suffix hi)))
      (fun k hready => scheduled_compactMapTail ht (end_mapEntry he) hf k hready)
end

theorem original_document_schedule {q r : SurfPos} {ev : List Event}
    (h : TLBareDocument q r ev) (hf : DocFollow (skipSep r)) :
    Completed (fun o => o=.root q) none q r := by
  cases h with
  | mk _ _ _ hn _ =>
    exact scheduled_node (A:=fun o => o=.root q) hn (.root q) rfl (.root _) rfl (.inl hf) none (ready_seed _)

#print axioms original_document_schedule
#print axioms ready_comments
#print axioms erase
#print axioms value'
end L4YAML.Tests.Guards.GrammarLayoutSchedule
