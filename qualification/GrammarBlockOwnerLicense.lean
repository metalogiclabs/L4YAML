import GrammarBlockCustody
open L4YAML L4YAML.Surface L4YAML.Scanner
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.Serialization.SerializationWellFormed (Event)
open L4YAML.Proofs.SurfaceSpan
open L4YAML.Tests.Guards.GrammarBlockOwnerPlan
open L4YAML.Tests.Guards.GrammarOwnedColonGrammar
open L4YAML.Tests.Guards.GrammarOuterTrailing
namespace L4YAML.Tests.Guards.GrammarBlockOwnerLicense

abbrev Warrant := Owner → Prop
def add (A : Warrant) (o : Owner) : Warrant := fun p => A p ∨ p=o

/-- A source scalar may consume only a producer warrant whose actual
earlier marker is in the plan.  The implicit-key grant retains the original
key derivation and colon together, rather than assigning the colon's column. -/
inductive Licensed : Warrant → Warrant → SurfPos → SurfPos → Prop where
  | nil {A q} : Licensed A A q q
  | trivia {A q r} : r.chars <:+ q.chars → skipSep q=skipSep r → Licensed A A q r
  | ordinary {A q r} : Ordinary q r → Licensed A A q r
  | keyPlain {A q r} : SNsPlainOneLine .blockKey q r → KeyFollow r → Licensed A A q r
  | nodePlain {A o q r e} : A o → Custody o q → SNsPlainMultiLine o.floor .flowOut q r →
      SSLComments r e → OwnerFollow o.floor e → Licensed A A q r
  | literal {A o q r} : A o → Custody o q → SCLLiteral o.floor q r →
      BlockScalarEnd (SCLLiteral o.floor) o.floor q r → Licensed A A q r
  | folded {A o q r} : A o → Custody o q → SCLFolded o.floor q r →
      BlockScalarEnd (SCLFolded o.floor) o.floor q r → Licensed A A q r
  | dash {A q r} : GLit '-' q r → blankHead r.chars=true →
      Licensed A (add A (.sequence q)) q r
  | question {A q r} : GLit '?' q r → BlockQuestionAt r →
      Licensed A (add A (.explicitKey q)) q r
  | explicitColon {A q r} : GLit ':' q r → colonAt q=true →
      Licensed A (add A (.explicitValue q)) q r
  | implicitPair {A key q r ev} : TImplicitKey key q ev → colonAt q=true →
      Licensed A A key q → GLit ':' q r →
      Licensed A (add A (.implicitValue key q)) key r
  | emptyColon {A q r} : GLit ':' q r → colonAt q=true →
      Licensed A (add A (.emptyValue q)) q r
  | append {A B C q r f} : Licensed A B q r → Licensed B C r f → Licensed A C q f
  | release {A B C q r} : Licensed A B q r → (∀ o, C o → B o) → Licensed A C q r

abbrev LocalPlan (A : Warrant) := Licensed A A

lemma use_producer {A : Warrant} {o : Owner} {q r f : SurfPos}
    (hp : Licensed A (add A o) q r) (hk : LocalPlan (add A o) r f) : LocalPlan A q f :=
  .release (.append hp hk) (fun _ h => .inl h)

lemma join {A : Warrant} {q r f : SurfPos} (h : LocalPlan A q r) (h' : LocalPlan A r f) : LocalPlan A q f :=
  .append h h'

lemma sep {A : Warrant} {n : Nat} {c : YamlContext} {q r : SurfPos} (h : SSeparate n c q r) : LocalPlan A q r :=
  .trivia (sSeparate_suffix h) (sep_skip h)
lemma indent {A : Warrant} {n : Nat} {q r : SurfPos} (h : SIndent n q r) : LocalPlan A q r :=
  .trivia (sIndent_suffix h) (sindent_skip h)
lemma comments {A : Warrant} {q r : SurfPos} (h : SSLComments q r) : LocalPlan A q r :=
  .trivia (sslComments_suffix h) (sslComments_skip h)
lemma inline {A : Warrant} {q r : SurfPos} (h : GOpt SSeparateInLine q r) : LocalPlan A q r :=
  .trivia (gopt_suffix (fun _ _ => sSeparateInLine_suffix) h) (by
    cases h with
    | none => rfl
    | some _ h => exact sepInLine_skip h)

lemma plan_properties {A : Warrant} {n : Nat} {c : YamlContext} {q r : SurfPos} {ev : List Event}
    (h : TCNsProperties n c q r ev) (he : SafeEnd r) : LocalPlan A q r := by
  cases h with
  | tagFirst _ _ _ _ _ ht hh =>
    cases hh with
    | none => exact Licensed.ordinary (.tag ht.1 (safeTag ht.1 he))
    | some _ _ _ hh => cases hh with
      | mk _ _ _ _ _ hs ha =>
        have htag := Licensed.ordinary (A:=A) (.tag ht.1 (safeTag ht.1 (safeSep hs.1)))
        have hank := Licensed.ordinary (A:=A) (.anchor ha.1)
        exact join htag (join (sep hs.1) hank)
  | anchorFirst _ _ _ _ _ ha hh =>
    cases hh with
    | none => exact Licensed.ordinary (A:=A) (.anchor ha.1)
    | some _ _ _ hh => cases hh with
      | mk _ _ _ _ _ hs ht =>
        have hank := Licensed.ordinary (A:=A) (.anchor ha.1)
        have htag := Licensed.ordinary (A:=A) (.tag ht.1 (safeTag ht.1 he))
        exact join hank (join (sep hs.1) htag)

lemma plan_sepProps {A : Warrant} {n : Nat} {c : YamlContext} {q r : SurfPos} {ev : List Event}
    (h : TOpt (TSeq (Lift (SSeparate n c)) (TCNsProperties n c)) q r ev) (he : SafeEnd r) : LocalPlan A q r := by
  cases h with
  | none => exact .nil
  | some _ _ _ h =>
    cases h with | mk _ _ _ _ _ hs hp => exact join (sep hs.1) (plan_properties hp he)
lemma plan_propsSep {A : Warrant} {n : Nat} {c : YamlContext} {q r : SurfPos} {ev : List Event}
    (h : TOpt (TSeq (TCNsProperties n c) (Lift (SSeparate n c))) q r ev) : LocalPlan A q r := by
  cases h with
  | none => exact .nil
  | some _ _ _ h =>
    cases h with | mk _ _ _ _ _ hp hs => exact join (plan_properties hp (safeSep hs.1)) (sep hs.1)

lemma content_value {A : Warrant} {o : Owner} {q r e : SurfPos} {ev : List Event}
    (h : TFlowContent o.floor .flowOut q r ev) (hcu : Custody o q) (ha : A o) (hc : SSLComments r e) (hf : OwnerFollow o.floor e) : LocalPlan A q r := by
  cases h with
  | plain _ _ _ _ h => exact Licensed.nodePlain ha hcu h hc hf
  | flowSeq _ _ _ _ _ h => exact Licensed.ordinary (.flowSeq h rfl (safeComments hc) (sslcomments_trailing hc))
  | flowMap _ _ _ _ _ h => exact Licensed.ordinary (.flowMap h rfl (safeComments hc) (sslcomments_trailing hc))
  | singleQ _ _ _ _ h => exact Licensed.ordinary (.singleQuote h (safeSingle h (safeComments hc)) (sslcomments_trailing hc))
  | doubleQ _ _ _ _ h => exact Licensed.ordinary (.doubleQuote h (sslcomments_trailing hc))

lemma flow_value {A : Warrant} {o : Owner} {q r e : SurfPos} {ev : List Event}
    (h : TFlowNode o.floor .flowOut q r ev) (hcu : Custody o q) (ha : A o) (hc : SSLComments r e) (hf : OwnerFollow o.floor e) : LocalPlan A q r := by
  cases h with
  | alias _ _ _ _ _ h => exact Licensed.ordinary (.alias h.1 (sslcomments_trailing hc))
  | content _ _ _ _ _ h => exact content_value h hcu ha hc hf
  | propsContent _ _ _ _ _ _ _ _ hp hs _ h =>
    exact join (plan_properties hp (safeSep hs)) (join (sep hs) (content_value h (custody_step hcu (.propertiesSep hp hs)) ha hc hf))
  | propsEmpty _ _ _ _ _ hp => exact plan_properties hp (safeComments hc)

lemma content_key {A : Warrant} {q r : SurfPos} {ev : List Event}
    (h : TFlowContent 0 .blockKey q r ev) (hf : KeyFollow r) : LocalPlan A q r := by
  have hs : SafeEnd r := by
    obtain ⟨land,hh,hc⟩ := hf
    obtain ⟨xs,col,rfl,_⟩ := colonAt_shape hc
    exact safeOptInline hh (safeColon (.mk xs col))
  cases h with
  | plain _ _ _ _ h => exact Licensed.keyPlain h hf
  | flowSeq _ _ _ _ _ h => exact Licensed.ordinary (.flowSeq h rfl hs (keyfollow_trailing hf))
  | flowMap _ _ _ _ _ h => exact Licensed.ordinary (.flowMap h rfl hs (keyfollow_trailing hf))
  | singleQ _ _ _ _ h => exact Licensed.ordinary (.singleQuote h (safeSingle h hs) (keyfollow_trailing hf))
  | doubleQ _ _ _ _ h => exact Licensed.ordinary (.doubleQuote h (keyfollow_trailing hf))

lemma flow_key {A : Warrant} {q r : SurfPos} {ev : List Event}
    (h : TFlowNode 0 .blockKey q r ev) (hf : KeyFollow r) : LocalPlan A q r := by
  cases h with
  | alias _ _ _ _ _ h => exact Licensed.ordinary (.alias h.1 (keyfollow_trailing hf))
  | content _ _ _ _ _ h => exact content_key h hf
  | propsContent _ _ _ _ _ _ _ _ hp hs _ h =>
    exact join (plan_properties hp (safeSep hs)) (join (sep hs) (content_key h hf))
  | propsEmpty _ _ _ _ _ hp =>
    obtain ⟨land,hh,hc⟩ := hf
    obtain ⟨xs,col,rfl,_⟩ := colonAt_shape hc
    exact plan_properties hp (safeOptInline hh (safeColon (.mk xs col)))

lemma implicit_key {A : Warrant} {q r : SurfPos} {ev : List Event} (h : TImplicitKey q r ev)
    (hc : colonAt r=true) : LocalPlan A q r := by
  cases h with
  | yamlKey _ _ _ hp hs => exact join (Licensed.keyPlain hp ⟨_,hs,hc⟩) (inline hs)
  | jsonKey _ _ _ _ hp hs => exact join (flow_key hp ⟨_,hs,hc⟩) (inline hs)




mutual
lemma plan_node {A : Warrant} {n c q r ev} :
    TBlockNode n c q r ev → ∀ o : Owner, o.floor=n → OwnerStart o q → A o → OwnerFollow n r → LocalPlan A q r
  | .blockLiteral _ _ _ _ _ _ _ hs hp _ hl he, o, ho, hstart, hperm, hf =>
    join (sep hs) (join (plan_propsSep hp) (Licensed.literal hperm (custody_optProps ho (custody_step (custody_start hstart) (by rw [ho]; exact .sep hs)) hp) (by rw [ho]; exact hl) (by rw [ho]; exact he)))
  | .blockFolded _ _ _ _ _ _ _ hs hp _ hl he, o, ho, hstart, hperm, hf =>
    join (sep hs) (join (plan_propsSep hp) (Licensed.folded hperm (custody_optProps ho (custody_step (custody_start hstart) (by rw [ho]; exact .sep hs)) hp) (by rw [ho]; exact hl) (by rw [ho]; exact he)))
  | .blockSeq _ _ m _ _ _ _ _ _ hp hc he, o, ho, hstart, hperm, hf =>
    join (plan_sepProps hp (safeComments hc)) (join (comments hc)
      (plan_seq he (sslcomments_atLine hc) (follow_mono hf (floor_seq_le n m c))))
  | .blockMap _ _ m _ _ _ _ _ _ hp hc he, o, ho, hstart, hperm, hf =>
    join (plan_sepProps hp (safeComments hc)) (join (comments hc)
      (plan_map he (sslcomments_atLine hc) (follow_mono hf (by omega))))
  | .flowInBlock _ _ _ _ _ _ _ hs _ hn hc, o, ho, hstart, hperm, hf =>
    join (sep hs) (join (flow_value (o:=o) (by rw [ho]; exact hn) (custody_step (custody_start hstart) (by rw [ho]; exact .sep hs)) hperm hc (by rw [ho]; exact hf)) (comments hc))
  | .emptyNode _ _ _ _ hc, o, ho, hstart, hperm, hf => comments hc

lemma plan_indented {A : Warrant} {n c q r ev} :
    TBlockIndented n c q r ev → ∀ o : Owner, o.floor=n+1 → OwnerStart o q → A o → q.col=n+1 → OwnerFollow (n+1) r → LocalPlan A q r
  | .compactSeq _ _ m _ _ _ _ hi he, o, ho, hstart, hperm, hq, hf =>
    join (indent hi) (plan_compactSeq he (by rw [sindent_col hi,hq])
      (follow_mono hf (by omega)))
  | .compactMap _ _ m _ _ _ _ hi he, o, ho, hstart, hperm, hq, hf =>
    join (indent hi) (plan_compactMap he (by rw [sindent_col hi,hq])
      (follow_mono hf (by omega)))
  | .node _ _ _ _ _ hn, o, ho, hstart, hperm, hq, hf => plan_node hn o ho hstart hperm hf
  | .empty _ _ _ _ hc, o, ho, hstart, hperm, hq, hf => comments hc

lemma plan_seq {A : Warrant} {n q r ev} :
    TBlockSeqEntries n q r ev → AtLine q → OwnerFollow (n+1) r → LocalPlan A q r
  | .single _ _ s₁ s₂ _ _ _ hi hl hn he, hq, hf => by
    have hs₁ : s₁.col=n := actual_indent_col hi hq (by cases hl; simp)
    have hs₂ : s₂.col=n+1 := by cases hl; simp_all
    exact join (indent hi) (use_producer (.dash hl (dash_blank hl hn he))
      (plan_indented he (.sequence s₁) (by simp [Owner.floor,hs₁]) (.sequence hl) (.inr rfl) hs₂ hf))
  | .cons _ _ s₁ s₂ m _ _ _ hi hl hn he ht, hq, hf => by
    have hs₁ : s₁.col=n := actual_indent_col hi hq (by cases hl; simp)
    have hs₂ : s₂.col=n+1 := by cases hl; simp_all
    have hm := end_indented he
    exact join (indent hi) (join (use_producer (.dash hl (dash_blank hl hn he))
      (plan_indented he (.sequence s₁) (by simp [Owner.floor,hs₁]) (.sequence hl) (.inr rfl) hs₂ (seq_next_follow ht hm)))
        (plan_seq ht hm hf))

lemma plan_mapEntry {A : Warrant} {n q r ev} :
    TBlockMapEntry n q r ev → q.col=n → OwnerFollow (n+1) r → LocalPlan A q r
  | .explicit _ _ s₁ s₂ s₃ s₄ _ _ _ hl hq hk hi hc hb hv, hcol, hf => by
    have hs₁ : s₁.col=n+1 := by cases hl; simp_all
    have hs₂ := end_indented hk
    have hs₃ : s₃.col=n := actual_indent_col hi hs₂ (by cases hc; simp)
    have hs₄ : s₄.col=n+1 := by cases hc; simp_all
    have hstop := next_colon hi hc hs₂
    have hvcol := colonAt_iff.mpr (colon_ind_blank hc hb)
    exact join (use_producer (.question hl hq)
      (plan_indented hk (.explicitKey q) (by simp [Owner.floor,hcol]) (.explicitKey hl) (.inr rfl) hs₁ hstop))
        (join (indent hi) (use_producer (.explicitColon hc hvcol)
          (plan_indented hv (.explicitValue s₃) (by simp [Owner.floor,hs₃]) (.explicitValue hc) (.inr rfl) hs₄ hf)))
  | .explicitEmpty _ _ s₁ _ _ hl hq hk, hcol, hf => by
    have hs₁ : s₁.col=n+1 := by cases hl; simp_all
    exact use_producer (.question hl hq)
      (plan_indented hk (.explicitKey q) (by simp [Owner.floor,hcol]) (.explicitKey hl) (.inr rfl) hs₁ hf)
  | .implicitKeyNode _ _ s₁ s₂ _ _ _ hk hl hn, hcol, hf => by
    have hc := colonAt_iff.mpr (colon_ind hl (node_sepHead hn (by cases hl; simp)))
    exact use_producer (.implicitPair hk hc (implicit_key hk hc) hl)
        (plan_node hn (.implicitValue q s₁) (by simp [Owner.floor,hcol]) (.implicitValue hl (key_cle hk)) (.inr rfl) hf)
  | .implicitKeyEmpty _ _ s₁ s₂ _ _ hk hl hc, hcol, hf => by
    have hcol' := colonAt_iff.mpr (colon_ind hl (comments_sepHead hl hc))
    exact use_producer (.implicitPair hk hcol' (implicit_key hk hcol') hl) (comments hc)
  | .emptyKeyNode _ _ s₁ _ _ hl hn, hcol, hf => by
    have hc := colonAt_iff.mpr (colon_ind hl (node_sepHead hn (by cases hl; simp)))
    exact use_producer (.emptyColon hl hc)
      (plan_node hn (.emptyValue q) (by simp [Owner.floor,hcol]) (.emptyValue hl) (.inr rfl) hf)
  | .emptyKeyEmpty _ _ s₁ _ hl hc, hcol, hf =>
    use_producer (.emptyColon hl (colonAt_iff.mpr (colon_ind hl (comments_sepHead hl hc)))) (comments hc)

lemma plan_map {A : Warrant} {n q r ev} :
    TBlockMapEntries n q r ev → AtLine q → OwnerFollow (n+1) r → LocalPlan A q r
  | .single _ _ s₁ _ _ hi he, hq, hf =>
    join (indent hi) (plan_mapEntry he (entry_col hi he hq) hf)
  | .cons _ _ s₁ m _ _ _ hi he _ ht, hq, hf =>
    join (indent hi) (join
      (plan_mapEntry he (entry_col hi he hq) (map_next_follow ht (end_mapEntry he)))
      (plan_map ht (end_mapEntry he) hf))

lemma plan_compactSeq {A : Warrant} {n q r ev} :
    TCompactSeq n q r ev → q.col=n → OwnerFollow (n+1) r → LocalPlan A q r
  | .mk _ _ s₁ m _ _ _ hl hn he ht, hq, hf => by
    have hs₁ : s₁.col=n+1 := by cases hl; simp_all
    exact join (use_producer (.dash hl (dash_blank hl hn he))
      (plan_indented he (.sequence q) (by simp [Owner.floor,hq]) (.sequence hl) (.inr rfl) hs₁
        (compactSeqTail_follow ht (end_indented he) hf)))
        (plan_compactSeqTail ht (end_indented he) hf)
lemma plan_compactSeqTail {A : Warrant} {n q r ev} :
    TCompactSeqTail n q r ev → AtLine q → OwnerFollow (n+1) r → LocalPlan A q r
  | .nil _ _, hq, hf => .nil
  | .cons _ _ s₁ s₂ m _ _ _ hi hl hn he ht, hq, hf => by
    have hs₁ : s₁.col=n := actual_indent_col hi hq (by cases hl; simp)
    have hs₂ : s₂.col=n+1 := by cases hl; simp_all
    exact join (indent hi) (join (use_producer (.dash hl (dash_blank hl hn he))
      (plan_indented he (.sequence s₁) (by simp [Owner.floor,hs₁]) (.sequence hl) (.inr rfl) hs₂
        (compactSeqTail_follow ht (end_indented he) hf)))
        (plan_compactSeqTail ht (end_indented he) hf))
lemma plan_compactMap {A : Warrant} {n q r ev} :
    TCompactMap n q r ev → q.col=n → OwnerFollow (n+1) r → LocalPlan A q r
  | .mk _ _ m _ _ _ he ht, hq, hf =>
    join (plan_mapEntry he hq (compactMapTail_follow ht (end_mapEntry he) hf))
      (plan_compactMapTail ht (end_mapEntry he) hf)
lemma plan_compactMapTail {A : Warrant} {n q r ev} :
    TCompactMapTail n q r ev → AtLine q → OwnerFollow (n+1) r → LocalPlan A q r
  | .nil _ _, hq, hf => .nil
  | .cons _ _ s₁ m _ _ _ hi _ he ht, hq, hf =>
    join (indent hi) (join
      (plan_mapEntry he (entry_col hi he hq) (compactMapTail_follow ht (end_mapEntry he) hf))
      (plan_compactMapTail ht (end_mapEntry he) hf))
end


theorem bare_document_licensed {q r : SurfPos} {ev : List Event}
    (h : TLBareDocument q r ev) (hf : DocFollow (skipSep r)) :
    LocalPlan (fun o => o=.root q) q r := by
  cases h with
  | mk _ _ _ hn _ => exact plan_node hn (.root q) rfl (.root _) rfl (.inl hf)

open L4YAML.CharPredicates
open L4YAML.Tests.Guards.OwedSeedPrice (behindMark)

inductive LicensedDocumentPiece : SurfPos → SurfPos → Prop where
  | trivia {q r} : r.chars <:+ q.chars → skipSep q=skipSep r → LicensedDocumentPiece q r
  | directive {q r} : SLDirective q r → LicensedDocumentPiece q r
  | start {q r} : SCDirectivesEnd q r → r.chars.head?.all isBlankBool=true → LicensedDocumentPiece q r
  | finish {q r} : SCDocumentEnd q r → r.chars.head?.all isBlankBool=true → LicensedDocumentPiece q r
  | body {q r ev} : TLBareDocument q r ev → DocFollow (skipSep r) →
      LocalPlan (fun o => o=.root q) q r → LicensedDocumentPiece q r

/-- Every original stream, including explicit and directive documents, carries
a fresh source license environment for each genuine bare document body. -/
theorem original_stream_licensed {i : String} {ev : List Event} (h : TraceOf i ev) :
    ∃ col, GStar LicensedDocumentPiece (behindMark i.toList) ⟨[],col⟩ := by
  obtain ⟨col,hp⟩ := original_stream_owner_plan h
  refine ⟨col,gstar_mono (fun q r h => ?_) hp⟩
  cases h with
  | trivia hs he => exact .trivia hs he
  | directive hd => exact .directive hd
  | start hm hb => exact .start hm hb
  | finish hm hb => exact .finish hm hb
  | body hb hf _ => exact .body hb hf (bare_document_licensed hb hf)

#print axioms original_stream_licensed
#print axioms bare_document_licensed

end L4YAML.Tests.Guards.GrammarBlockOwnerLicense
