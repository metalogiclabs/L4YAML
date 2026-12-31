import GrammarBlockOwnerCountermodel
import GrammarOwnedColonGrammar

open L4YAML L4YAML.Surface L4YAML.Scanner L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.Serialization.SerializationWellFormed (Event)
open L4YAML.Proofs.SurfaceSpan
open L4YAML.Tests.Guards.GrammarOwnedColonTape
open L4YAML.Tests.Guards.GrammarOwnedColonGrammar
open L4YAML.Tests.Guards.GrammarOuterTrailing
open L4YAML.Tests.Guards.GrammarRoleTape (Role Demand Read Action Can)
open L4YAML.Tests.Guards.GrammarContextTape (inside)
open L4YAML.Tests.Guards.GrammarAtomicPlan (blank_native)
namespace L4YAML.Tests.Guards.GrammarBlockOwnerPlan

/-- A value's source floor belongs to a concrete source producer, not to the
column of the current native cursor or to an arbitrary outside lexical read. -/
inductive Owner where
  | root (start : SurfPos)
  | sequence (dash : SurfPos)
  | explicitKey (question : SurfPos)
  | explicitValue (colon : SurfPos)
  | implicitValue (key colon : SurfPos)
  | emptyValue (colon : SurfPos)

def Owner.floor : Owner → Nat
  | .root _ => 0
  | .sequence s | .explicitKey s | .explicitValue s | .emptyValue s => s.col+1
  | .implicitValue key _ => key.col+1

/-- The next source object is the end, a document marker, or a lower
indentation. The document-field alternative is essential at floor zero. -/
def OwnerFollow (n : Nat) (r : SurfPos) : Prop :=
  DocFollow (skipSep r) ∨ (skipSep r).col < n

lemma follow_mono {n k : Nat} {r : SurfPos} (h : OwnerFollow n r) (hk : n≤k) : OwnerFollow k r :=
  h.elim Or.inl (fun hn => .inr (Nat.lt_of_lt_of_le hn hk))

/-- Ends of actual block nodes are line starts or EOF. -/
def AtLine (r : SurfPos) : Prop := r.col=0 ∨ r.chars=[]

lemma sbcomment_atLine {q r : SurfPos} (h : SBComment q r) : AtLine r := by
  cases h with
  | eof _ => exact .inr rfl
  | «break» _ _ hb => cases hb <;> exact .inl rfl

lemma slcomment_atLine {q r : SurfPos} (h : SLComment q r) : AtLine r := by
  cases h with | mk _ _ _ _ _ hb => exact sbcomment_atLine hb

lemma line_comments_atLine {q r : SurfPos} (h : GStar SLComment q r) (hq : AtLine q) : AtLine r := by
  induction h with
  | nil => exact hq
  | cons _ _ _ h1 _ ih => exact ih (slcomment_atLine h1)

lemma sslcomments_atLine {q r : SurfPos} (h : SSLComments q r) : AtLine r := by
  cases h with
  | startOfLine _ _ hh => exact line_comments_atLine hh (.inl rfl)
  | withComment _ _ _ hs hg =>
    exact line_comments_atLine hg (by cases hs <;> exact sbcomment_atLine (by assumption))

/-- The owner is the actual preceding producer, including the original
implicit key's column.  Preparation may consume only genuine source
separation and properties, never a different block node. -/
inductive OwnerStart : Owner → SurfPos → Prop where
  | root (q) : OwnerStart (.root q) q
  | sequence {q r} : GLit '-' q r → OwnerStart (.sequence q) r
  | explicitKey {q r} : GLit '?' q r → OwnerStart (.explicitKey q) r
  | explicitValue {q r} : GLit ':' q r → OwnerStart (.explicitValue q) r
  | implicitValue {key q r} : GLit ':' q r → key.col≤q.col → OwnerStart (.implicitValue key q) r
  | emptyValue {q r} : GLit ':' q r → OwnerStart (.emptyValue q) r

lemma owner_start_ge {o : Owner} {q : SurfPos} (h : OwnerStart o q) : o.floor≤q.col := by
  cases h with
  | root => simp [Owner.floor]
  | sequence h | explicitKey h | explicitValue h | emptyValue h => cases h; simp [Owner.floor]
  | implicitValue h hk => cases h; simp [Owner.floor] at *; omega

inductive PrepStep (n : Nat) : SurfPos → SurfPos → Prop where
  | sep {c q r} : SSeparate n c q r → PrepStep n q r
  | propertiesSep {c d q m r ev} : TCNsProperties n c q m ev → SSeparate n d m r → PrepStep n q r

def Custody (o : Owner) (q : SurfPos) : Prop :=
  ∃ s, OwnerStart o s ∧ GStar (PrepStep o.floor) s q

lemma custody_start {o : Owner} {q : SurfPos} (h : OwnerStart o q) : Custody o q :=
  ⟨q,h,.nil _⟩

lemma custody_step {o : Owner} {q r : SurfPos} (h : Custody o q)
    (hs : PrepStep o.floor q r) : Custody o r := by
  obtain ⟨s,ho,ht⟩ := h
  exact ⟨s,ho,L4YAML.Proofs.Serialization.TraceOf.gstar_append ht (.cons _ _ _ hs (.nil _))⟩

lemma custody_ge {o : Owner} {q : SurfPos} (h : Custody o q) : o.floor≤q.col := by
  obtain ⟨s,ho,ht⟩ := h
  have hg := owner_start_ge ho
  clear ho
  induction ht with
  | nil => exact hg
  | cons _ _ _ h _ ih =>
    apply ih
    cases h with
    | sep h => exact sep_ge h hg
    | propertiesSep h hs => exact sep_ge hs (props_ge hg h)

lemma custody_optProps {o : Owner} {n : Nat} {c : YamlContext} {q r : SurfPos} {ev : List Event}
    (ho : o.floor=n) (hc : Custody o q)
    (h : TOpt (TSeq (TCNsProperties n c) (Lift (SSeparate n c))) q r ev) : Custody o r := by
  cases h with
  | none => exact hc
  | some _ _ _ h =>
    cases h with
    | mk _ _ _ _ _ hp hs =>
      exact custody_step hc (by rw [ho]; exact .propertiesSep hp hs.1)

/-- Only actual non-scalar leaf/collection producers inhabit this form.
An arbitrary balanced tape containing a weak plain Read does not. -/
inductive Ordinary : SurfPos → SurfPos → Prop where
  | tag {q r} : SCNsTagProperty q r → TagStop r → Ordinary q r
  | anchor {q r} : SCNsAnchorProperty q r → Ordinary q r
  | alias {q r} : SCNsAliasNode q r → TrailingEnd r → Ordinary q r
  | singleQuote {n c q r} : SCSingleQuoted n c q r → NotQuote r → TrailingEnd r → Ordinary q r
  | doubleQuote {n c q r} : SCDoubleQuoted n c q r → TrailingEnd r → Ordinary q r
  | flowSeq {n c q r ev} : TFlowSequence n c q r ev → inside c=false → SafeEnd r → TrailingEnd r → Ordinary q r
  | flowMap {n c q r ev} : TFlowMapping n c q r ev → inside c=false → SafeEnd r → TrailingEnd r → Ordinary q r

lemma ordinary_balanced {q r : SurfPos} (h : Ordinary q r) : Balanced false .quiet .any .any q r none := by
  cases h with
  | tag h hs => exact bcast (oneProp (.tag h hs))
  | anchor h => exact bcast (oneProp (.anchor h))
  | alias h ht => exact bcast (onePlain (.alias h (fun _ => ht)))
  | singleQuote h hs ht => exact bcast (oneJson (.quotedSingle h hs (fun _ => ht)))
  | doubleQuote h ht => exact bcast (oneJson (.quotedDouble h (fun _ => ht)))
  | flowSeq h hav hs ht =>
    have hh := tFlowSequenceTape h hs (fun _ => ht)
    rw [hav] at hh
    exact bcast hh
  | flowMap h hav hs ht =>
    have hh := tFlowMappingTape h hs (fun _ => ht)
    rw [hav] at hh
    exact bcast hh

inductive ColonOwner : Owner → SurfPos → Prop where
  | explicitValue (q) : ColonOwner (.explicitValue q) q
  | implicitValue (key q) : ColonOwner (.implicitValue key q) q
  | emptyValue (q) : ColonOwner (.emptyValue q) q

/-- Atomic source schedule separates non-scalar native steps, retains
the producer for each scalar, and records the _original_ key's colon or
the node's trailing comments and lower-indent/document continuation. -/
inductive Piece : SurfPos → SurfPos → Prop where
  | trivia {q r} : r.chars <:+ q.chars → skipSep q=skipSep r → Piece q r
  | other {q r} : Ordinary q r → Piece q r
  | dash {q r} : GLit '-' q r → blankHead r.chars=true → Piece q r
  | question {q r} : GLit '?' q r → BlockQuestionAt r → Piece q r
  | colon {q r} (o : Owner) : ColonOwner o q → GLit ':' q r → colonAt q=true → Piece q r
  | literal {q r} (o : Owner) : Custody o q → SCLLiteral o.floor q r → BlockScalarEnd (SCLLiteral o.floor) o.floor q r → Piece q r
  | folded {q r} (o : Owner) : Custody o q → SCLFolded o.floor q r → BlockScalarEnd (SCLFolded o.floor) o.floor q r → Piece q r
  | plainKey {q r} : SNsPlainOneLine .blockKey q r → KeyFollow r → Piece q r
  | plainNode {q r e} (o : Owner) :
      Custody o q → SNsPlainMultiLine o.floor .flowOut q r → SSLComments r e → OwnerFollow o.floor e → Piece q r

abbrev Plan := GStar Piece
lemma singleton {q r : SurfPos} (h : Piece q r) : Plan q r := .cons _ _ _ h (.nil _)
lemma join {q r f : SurfPos} (h : Plan q r) (h' : Plan r f) : Plan q f :=
  L4YAML.Proofs.Serialization.TraceOf.gstar_append h h'
lemma sep {n : Nat} {c : YamlContext} {q r : SurfPos} (h : SSeparate n c q r) : Plan q r :=
  singleton (.trivia (sSeparate_suffix h) (sep_skip h))
lemma indent {n : Nat} {q r : SurfPos} (h : SIndent n q r) : Plan q r :=
  singleton (.trivia (sIndent_suffix h) (sindent_skip h))
lemma comments {q r : SurfPos} (h : SSLComments q r) : Plan q r :=
  singleton (.trivia (sslComments_suffix h) (sslComments_skip h))
lemma inline {q r : SurfPos} (h : GOpt SSeparateInLine q r) : Plan q r :=
  singleton (.trivia (gopt_suffix (fun _ _ => sSeparateInLine_suffix) h) (by
    cases h with
    | none => rfl
    | some _ h => exact sepInLine_skip h))

lemma plan_properties {n : Nat} {c : YamlContext} {q r : SurfPos} {ev : List Event}
    (h : TCNsProperties n c q r ev) (he : SafeEnd r) : Plan q r := by
  cases h with
  | tagFirst _ _ _ _ _ ht hh =>
    cases hh with
    | none => exact singleton (.other (.tag ht.1 (safeTag ht.1 he)))
    | some _ _ _ hh => cases hh with
      | mk _ _ _ _ _ hs ha =>
        have htag := singleton (.other (.tag ht.1 (safeTag ht.1 (safeSep hs.1))))
        have hank := singleton (.other (.anchor ha.1))
        exact join htag (join (sep hs.1) hank)
  | anchorFirst _ _ _ _ _ ha hh =>
    cases hh with
    | none => exact singleton (.other (.anchor ha.1))
    | some _ _ _ hh => cases hh with
      | mk _ _ _ _ _ hs ht =>
        have hank := singleton (.other (.anchor ha.1))
        have htag := singleton (.other (.tag ht.1 (safeTag ht.1 he)))
        exact join hank (join (sep hs.1) htag)

lemma plan_sepProps {n : Nat} {c : YamlContext} {q r : SurfPos} {ev : List Event}
    (h : TOpt (TSeq (Lift (SSeparate n c)) (TCNsProperties n c)) q r ev) (he : SafeEnd r) : Plan q r := by
  cases h with
  | none => exact .nil _
  | some _ _ _ h =>
    cases h with | mk _ _ _ _ _ hs hp => exact join (sep hs.1) (plan_properties hp he)
lemma plan_propsSep {n : Nat} {c : YamlContext} {q r : SurfPos} {ev : List Event}
    (h : TOpt (TSeq (TCNsProperties n c) (Lift (SSeparate n c))) q r ev) : Plan q r := by
  cases h with
  | none => exact .nil _
  | some _ _ _ h =>
    cases h with | mk _ _ _ _ _ hp hs => exact join (plan_properties hp (safeSep hs.1)) (sep hs.1)

lemma content_value {o : Owner} {q r e : SurfPos} {ev : List Event}
    (h : TFlowContent o.floor .flowOut q r ev) (hcu : Custody o q) (hc : SSLComments r e) (hf : OwnerFollow o.floor e) : Plan q r := by
  cases h with
  | plain _ _ _ _ h => exact singleton (.plainNode o hcu h hc hf)
  | flowSeq _ _ _ _ _ h => exact singleton (.other (.flowSeq h rfl (safeComments hc) (sslcomments_trailing hc)))
  | flowMap _ _ _ _ _ h => exact singleton (.other (.flowMap h rfl (safeComments hc) (sslcomments_trailing hc)))
  | singleQ _ _ _ _ h => exact singleton (.other (.singleQuote h (safeSingle h (safeComments hc)) (sslcomments_trailing hc)))
  | doubleQ _ _ _ _ h => exact singleton (.other (.doubleQuote h (sslcomments_trailing hc)))

lemma flow_value {o : Owner} {q r e : SurfPos} {ev : List Event}
    (h : TFlowNode o.floor .flowOut q r ev) (hcu : Custody o q) (hc : SSLComments r e) (hf : OwnerFollow o.floor e) : Plan q r := by
  cases h with
  | alias _ _ _ _ _ h => exact singleton (.other (.alias h.1 (sslcomments_trailing hc)))
  | content _ _ _ _ _ h => exact content_value h hcu hc hf
  | propsContent _ _ _ _ _ _ _ _ hp hs _ h =>
    exact join (plan_properties hp (safeSep hs)) (join (sep hs) (content_value h (custody_step hcu (.propertiesSep hp hs)) hc hf))
  | propsEmpty _ _ _ _ _ hp => exact plan_properties hp (safeComments hc)

lemma content_key {q r : SurfPos} {ev : List Event}
    (h : TFlowContent 0 .blockKey q r ev) (hf : KeyFollow r) : Plan q r := by
  have hs : SafeEnd r := by
    obtain ⟨land,hh,hc⟩ := hf
    obtain ⟨xs,col,rfl,_⟩ := colonAt_shape hc
    exact safeOptInline hh (safeColon (.mk xs col))
  cases h with
  | plain _ _ _ _ h => exact singleton (.plainKey h hf)
  | flowSeq _ _ _ _ _ h => exact singleton (.other (.flowSeq h rfl hs (keyfollow_trailing hf)))
  | flowMap _ _ _ _ _ h => exact singleton (.other (.flowMap h rfl hs (keyfollow_trailing hf)))
  | singleQ _ _ _ _ h => exact singleton (.other (.singleQuote h (safeSingle h hs) (keyfollow_trailing hf)))
  | doubleQ _ _ _ _ h => exact singleton (.other (.doubleQuote h (keyfollow_trailing hf)))

lemma flow_key {q r : SurfPos} {ev : List Event}
    (h : TFlowNode 0 .blockKey q r ev) (hf : KeyFollow r) : Plan q r := by
  cases h with
  | alias _ _ _ _ _ h => exact singleton (.other (.alias h.1 (keyfollow_trailing hf)))
  | content _ _ _ _ _ h => exact content_key h hf
  | propsContent _ _ _ _ _ _ _ _ hp hs _ h =>
    exact join (plan_properties hp (safeSep hs)) (join (sep hs) (content_key h hf))
  | propsEmpty _ _ _ _ _ hp =>
    obtain ⟨land,hh,hc⟩ := hf
    obtain ⟨xs,col,rfl,_⟩ := colonAt_shape hc
    exact plan_properties hp (safeOptInline hh (safeColon (.mk xs col)))

lemma implicit_key {q r : SurfPos} {ev : List Event} (h : TImplicitKey q r ev)
    (hc : colonAt r=true) : Plan q r := by
  cases h with
  | yamlKey _ _ _ hp hs => exact join (singleton (.plainKey hp ⟨_,hs,hc⟩)) (inline hs)
  | jsonKey _ _ _ _ hp hs => exact join (flow_key hp ⟨_,hs,hc⟩) (inline hs)



-- The original block syntax's own endpoint, not a scanner observation.
mutual
lemma end_node {n c q r ev} : TBlockNode n c q r ev → AtLine r
  | .blockLiteral _ _ _ _ _ _ _ _ _ _ _ h => by obtain ⟨_,_,_,hc⟩ := h; exact sslcomments_atLine hc
  | .blockFolded _ _ _ _ _ _ _ _ _ _ _ h => by obtain ⟨_,_,_,hc⟩ := h; exact sslcomments_atLine hc
  | .blockSeq _ _ _ _ _ _ _ _ _ _ _ h => end_seq h
  | .blockMap _ _ _ _ _ _ _ _ _ _ _ h => end_map h
  | .flowInBlock _ _ _ _ _ _ _ _ _ _ h => sslcomments_atLine h
  | .emptyNode _ _ _ _ h => sslcomments_atLine h
lemma end_indented {n c q r ev} : TBlockIndented n c q r ev → AtLine r
  | .compactSeq _ _ _ _ _ _ _ _ h => end_compactSeq h
  | .compactMap _ _ _ _ _ _ _ _ h => end_compactMap h
  | .node _ _ _ _ _ h => end_node h
  | .empty _ _ _ _ h => sslcomments_atLine h
lemma end_seq {n q r ev} : TBlockSeqEntries n q r ev → AtLine r
  | .single _ _ _ _ _ _ _ _ _ _ h => end_indented h
  | .cons _ _ _ _ _ _ _ _ _ _ _ _ h => end_seq h
lemma end_mapEntry {n q r ev} : TBlockMapEntry n q r ev → AtLine r
  | .explicit _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => end_indented h
  | .explicitEmpty _ _ _ _ _ _ _ h => end_indented h
  | .implicitKeyNode _ _ _ _ _ _ _ _ _ h => end_node h
  | .implicitKeyEmpty _ _ _ _ _ _ _ _ h => sslcomments_atLine h
  | .emptyKeyNode _ _ _ _ _ _ h => end_node h
  | .emptyKeyEmpty _ _ _ _ _ h => sslcomments_atLine h
lemma end_map {n q r ev} : TBlockMapEntries n q r ev → AtLine r
  | .single _ _ _ _ _ _ h => end_mapEntry h
  | .cons _ _ _ _ _ _ _ _ _ _ h => end_map h
lemma end_compactSeq {n q r ev} : TCompactSeq n q r ev → AtLine r
  | .mk _ _ _ _ _ _ _ _ _ h ht => end_compactSeqTail ht (end_indented h)
lemma end_compactSeqTail {n q r ev} : TCompactSeqTail n q r ev → AtLine q → AtLine r
  | .nil _ _, h => h
  | .cons _ _ _ _ _ _ _ _ _ _ _ h ht, _ => end_compactSeqTail ht (end_indented h)
lemma end_compactMap {n q r ev} : TCompactMap n q r ev → AtLine r
  | .mk _ _ _ _ _ _ h ht => end_compactMapTail ht (end_mapEntry h)
lemma end_compactMapTail {n q r ev} : TCompactMapTail n q r ev → AtLine q → AtLine r
  | .nil _ _, h => h
  | .cons _ _ _ _ _ _ _ _ _ h ht, _ => end_compactMapTail ht (end_mapEntry h)
end

lemma actual_indent_col {n : Nat} {q s : SurfPos} (h : SIndent n q s) (hq : AtLine q)
    (hne : s.chars≠[]) : s.col=n := by
  have hsub := sIndent_suffix h
  have hqne : q.chars≠[] := by intro he; have := hsub.length_le; rw [he] at this; simp at this; contradiction
  have qc := hq.resolve_right hqne
  rw [sindent_col h,qc,Nat.zero_add]

lemma dash_blank {n : Nat} {q r e : SurfPos} {ev : List Event}
    (hl : GLit '-' q r) (hn : GNot SNsChar r) (h : TBlockIndented n .blockIn r e ev) :
    blankHead r.chars=true := by
  have hh := dashAt_iff.mpr (dash_dashAt hl hn h)
  cases hl
  exact hh

lemma next_dash {n : Nat} {q s r : SurfPos}
    (hi : SIndent n q s) (hl : GLit '-' s r) (hq : AtLine q) :
    OwnerFollow (n+1) q := by
  have hcol := actual_indent_col hi hq (by cases hl; simp)
  right
  rw [sindent_skip hi]
  have he : skipSep s=s := by cases hl; rfl
  rw [he,hcol]
  omega

lemma next_colon {n : Nat} {q s r : SurfPos}
    (hi : SIndent n q s) (hl : GLit ':' s r) (hq : AtLine q) :
    OwnerFollow (n+1) q := by
  have hcol := actual_indent_col hi hq (by cases hl; simp)
  right
  rw [sindent_skip hi]
  have he : skipSep s=s := by cases hl; rfl
  rw [he,hcol]; omega

lemma next_entry {n : Nat} {q s r : SurfPos} {ev : List Event}
    (hi : SIndent n q s) (he : TBlockMapEntry n s r ev) (hq : AtLine q) : OwnerFollow (n+1) q := by
  have hh := mapEntry_head he
  have hcol := actual_indent_col hi hq hh.ne_nil
  right
  rw [sindent_skip hi,skipSep_stop (nsP_sepStop (hh.mono fun _ _ h => mapP_ns h)),hcol]; omega

lemma entry_col {n : Nat} {q s r : SurfPos} {ev : List Event}
    (hi : SIndent n q s) (h : TBlockMapEntry n s r ev) (hq : AtLine q) : s.col=n :=
  actual_indent_col hi hq (mapEntry_head h).ne_nil

lemma seq_next_follow {n : Nat} {q r : SurfPos} {ev : List Event}
    (h : TBlockSeqEntries n q r ev) (hq : AtLine q) : OwnerFollow (n+1) q := by
  cases h with
  | single _ _ _ _ _ _ _ hi hd _ _ => exact next_dash hi hd hq
  | cons _ _ _ _ _ _ _ _ hi hd _ _ _ => exact next_dash hi hd hq

lemma map_next_follow {n : Nat} {q r : SurfPos} {ev : List Event}
    (h : TBlockMapEntries n q r ev) (hq : AtLine q) : OwnerFollow (n+1) q := by
  cases h with
  | single _ _ _ _ _ hi he => exact next_entry hi he hq
  | cons _ _ _ _ _ _ _ hi he _ _ => exact next_entry hi he hq

lemma compactSeqTail_follow {n : Nat} {q r : SurfPos} {ev : List Event}
    (h : TCompactSeqTail n q r ev) (hq : AtLine q) (hf : OwnerFollow (n+1) r) :
    OwnerFollow (n+1) q := by
  cases h with
  | nil => exact hf
  | cons _ _ _ _ _ _ _ _ hi hd _ _ _ => exact next_dash hi hd hq
lemma compactMapTail_follow {n : Nat} {q r : SurfPos} {ev : List Event}
    (h : TCompactMapTail n q r ev) (hq : AtLine q) (hf : OwnerFollow (n+1) r) :
    OwnerFollow (n+1) q := by
  cases h with
  | nil => exact hf
  | cons _ _ _ _ _ _ _ hi _ he _ => exact next_entry hi he hq


lemma floor_seq_le (n m : Nat) (c : YamlContext) :
    n≤seqSpaces n c+m+1 := by cases c <;> simp [seqSpaces] <;> omega

-- The mutually recursive grammar producer emits a complete source plan.
-- It transports lexical follow and concrete owner through every block rule.
-- No native scanner outcome is an hypothesis.
mutual
lemma plan_node {n c q r ev} :
    TBlockNode n c q r ev → ∀ o : Owner, o.floor=n → OwnerStart o q → OwnerFollow n r → Plan q r
  | .blockLiteral _ _ _ _ _ _ _ hs hp _ hl he, o, ho, hstart, hf =>
    join (sep hs) (join (plan_propsSep hp) (singleton (.literal o (custody_optProps ho (custody_step (custody_start hstart) (by rw [ho]; exact .sep hs)) hp) (by rw [ho]; exact hl) (by rw [ho]; exact he))))
  | .blockFolded _ _ _ _ _ _ _ hs hp _ hl he, o, ho, hstart, hf =>
    join (sep hs) (join (plan_propsSep hp) (singleton (.folded o (custody_optProps ho (custody_step (custody_start hstart) (by rw [ho]; exact .sep hs)) hp) (by rw [ho]; exact hl) (by rw [ho]; exact he))))
  | .blockSeq _ _ m _ _ _ _ _ _ hp hc he, o, ho, hstart, hf =>
    join (plan_sepProps hp (safeComments hc)) (join (comments hc)
      (plan_seq he (sslcomments_atLine hc) (follow_mono hf (floor_seq_le n m c))))
  | .blockMap _ _ m _ _ _ _ _ _ hp hc he, o, ho, hstart, hf =>
    join (plan_sepProps hp (safeComments hc)) (join (comments hc)
      (plan_map he (sslcomments_atLine hc) (follow_mono hf (by omega))))
  | .flowInBlock _ _ _ _ _ _ _ hs _ hn hc, o, ho, hstart, hf =>
    join (sep hs) (join (flow_value (o:=o) (by rw [ho]; exact hn) (custody_step (custody_start hstart) (by rw [ho]; exact .sep hs)) hc (by rw [ho]; exact hf)) (comments hc))
  | .emptyNode _ _ _ _ hc, o, ho, hstart, hf => comments hc

lemma plan_indented {n c q r ev} :
    TBlockIndented n c q r ev → ∀ o : Owner, o.floor=n+1 → OwnerStart o q → q.col=n+1 → OwnerFollow (n+1) r → Plan q r
  | .compactSeq _ _ m _ _ _ _ hi he, o, ho, hstart, hq, hf =>
    join (indent hi) (plan_compactSeq he (by rw [sindent_col hi,hq])
      (follow_mono hf (by omega)))
  | .compactMap _ _ m _ _ _ _ hi he, o, ho, hstart, hq, hf =>
    join (indent hi) (plan_compactMap he (by rw [sindent_col hi,hq])
      (follow_mono hf (by omega)))
  | .node _ _ _ _ _ hn, o, ho, hstart, hq, hf => plan_node hn o ho hstart hf
  | .empty _ _ _ _ hc, o, ho, hstart, hq, hf => comments hc

lemma plan_seq {n q r ev} :
    TBlockSeqEntries n q r ev → AtLine q → OwnerFollow (n+1) r → Plan q r
  | .single _ _ s₁ s₂ _ _ _ hi hl hn he, hq, hf => by
    have hs₁ : s₁.col=n := actual_indent_col hi hq (by cases hl; simp)
    have hs₂ : s₂.col=n+1 := by cases hl; simp_all
    exact join (indent hi) (join (singleton (.dash hl (dash_blank hl hn he)))
      (plan_indented he (.sequence s₁) (by simp [Owner.floor,hs₁]) (.sequence hl) hs₂ hf))
  | .cons _ _ s₁ s₂ m _ _ _ hi hl hn he ht, hq, hf => by
    have hs₁ : s₁.col=n := actual_indent_col hi hq (by cases hl; simp)
    have hs₂ : s₂.col=n+1 := by cases hl; simp_all
    have hm := end_indented he
    exact join (indent hi) (join (singleton (.dash hl (dash_blank hl hn he)))
      (join (plan_indented he (.sequence s₁) (by simp [Owner.floor,hs₁]) (.sequence hl) hs₂ (seq_next_follow ht hm))
        (plan_seq ht hm hf)))

lemma plan_mapEntry {n q r ev} :
    TBlockMapEntry n q r ev → q.col=n → OwnerFollow (n+1) r → Plan q r
  | .explicit _ _ s₁ s₂ s₃ s₄ _ _ _ hl hq hk hi hc hb hv, hcol, hf => by
    have hs₁ : s₁.col=n+1 := by cases hl; simp_all
    have hs₂ := end_indented hk
    have hs₃ : s₃.col=n := actual_indent_col hi hs₂ (by cases hc; simp)
    have hs₄ : s₄.col=n+1 := by cases hc; simp_all
    have hstop := next_colon hi hc hs₂
    have hvcol := colonAt_iff.mpr (colon_ind_blank hc hb)
    exact join (singleton (.question hl hq))
      (join (plan_indented hk (.explicitKey q) (by simp [Owner.floor,hcol]) (.explicitKey hl) hs₁ hstop)
        (join (indent hi) (join (singleton (.colon (.explicitValue s₃) (.explicitValue _) hc hvcol))
          (plan_indented hv (.explicitValue s₃) (by simp [Owner.floor,hs₃]) (.explicitValue hc) hs₄ hf))))
  | .explicitEmpty _ _ s₁ _ _ hl hq hk, hcol, hf => by
    have hs₁ : s₁.col=n+1 := by cases hl; simp_all
    exact join (singleton (.question hl hq))
      (plan_indented hk (.explicitKey q) (by simp [Owner.floor,hcol]) (.explicitKey hl) hs₁ hf)
  | .implicitKeyNode _ _ s₁ s₂ _ _ _ hk hl hn, hcol, hf => by
    have hc := colonAt_iff.mpr (colon_ind hl (node_sepHead hn (by cases hl; simp)))
    exact join (implicit_key hk hc)
      (join (singleton (.colon (.implicitValue q s₁) (.implicitValue _ _) hl hc))
        (plan_node hn (.implicitValue q s₁) (by simp [Owner.floor,hcol]) (.implicitValue hl (key_cle hk)) hf))
  | .implicitKeyEmpty _ _ s₁ s₂ _ _ hk hl hc, hcol, hf => by
    have hcol' := colonAt_iff.mpr (colon_ind hl (comments_sepHead hl hc))
    exact join (implicit_key hk hcol')
      (join (singleton (.colon (.implicitValue q s₁) (.implicitValue _ _) hl hcol')) (comments hc))
  | .emptyKeyNode _ _ s₁ _ _ hl hn, hcol, hf => by
    have hc := colonAt_iff.mpr (colon_ind hl (node_sepHead hn (by cases hl; simp)))
    exact join (singleton (.colon (.emptyValue q) (.emptyValue _) hl hc))
      (plan_node hn (.emptyValue q) (by simp [Owner.floor,hcol]) (.emptyValue hl) hf)
  | .emptyKeyEmpty _ _ s₁ _ hl hc, hcol, hf =>
    join (singleton (.colon (.emptyValue q) (.emptyValue _) hl (colonAt_iff.mpr (colon_ind hl (comments_sepHead hl hc)))))
      (comments hc)

lemma plan_map {n q r ev} :
    TBlockMapEntries n q r ev → AtLine q → OwnerFollow (n+1) r → Plan q r
  | .single _ _ s₁ _ _ hi he, hq, hf =>
    join (indent hi) (plan_mapEntry he (entry_col hi he hq) hf)
  | .cons _ _ s₁ m _ _ _ hi he _ ht, hq, hf =>
    join (indent hi) (join
      (plan_mapEntry he (entry_col hi he hq) (map_next_follow ht (end_mapEntry he)))
      (plan_map ht (end_mapEntry he) hf))

lemma plan_compactSeq {n q r ev} :
    TCompactSeq n q r ev → q.col=n → OwnerFollow (n+1) r → Plan q r
  | .mk _ _ s₁ m _ _ _ hl hn he ht, hq, hf => by
    have hs₁ : s₁.col=n+1 := by cases hl; simp_all
    exact join (singleton (.dash hl (dash_blank hl hn he)))
      (join (plan_indented he (.sequence q) (by simp [Owner.floor,hq]) (.sequence hl) hs₁
        (compactSeqTail_follow ht (end_indented he) hf))
        (plan_compactSeqTail ht (end_indented he) hf))
lemma plan_compactSeqTail {n q r ev} :
    TCompactSeqTail n q r ev → AtLine q → OwnerFollow (n+1) r → Plan q r
  | .nil _ _, hq, hf => .nil _
  | .cons _ _ s₁ s₂ m _ _ _ hi hl hn he ht, hq, hf => by
    have hs₁ : s₁.col=n := actual_indent_col hi hq (by cases hl; simp)
    have hs₂ : s₂.col=n+1 := by cases hl; simp_all
    exact join (indent hi) (join (singleton (.dash hl (dash_blank hl hn he)))
      (join (plan_indented he (.sequence s₁) (by simp [Owner.floor,hs₁]) (.sequence hl) hs₂
        (compactSeqTail_follow ht (end_indented he) hf))
        (plan_compactSeqTail ht (end_indented he) hf)))
lemma plan_compactMap {n q r ev} :
    TCompactMap n q r ev → q.col=n → OwnerFollow (n+1) r → Plan q r
  | .mk _ _ m _ _ _ he ht, hq, hf =>
    join (plan_mapEntry he hq (compactMapTail_follow ht (end_mapEntry he) hf))
      (plan_compactMapTail ht (end_mapEntry he) hf)
lemma plan_compactMapTail {n q r ev} :
    TCompactMapTail n q r ev → AtLine q → OwnerFollow (n+1) r → Plan q r
  | .nil _ _, hq, hf => .nil _
  | .cons _ _ s₁ m _ _ _ hi _ he ht, hq, hf =>
    join (indent hi) (join
      (plan_mapEntry he (entry_col hi he hq) (compactMapTail_follow ht (end_mapEntry he) hf))
      (plan_compactMapTail ht (end_mapEntry he) hf))
end

theorem bare_document_owner_plan {q r : SurfPos} {ev : List Event}
    (h : TLBareDocument q r ev) (hf : DocFollow (skipSep r)) : Plan q r := by
  cases h with
  | mk _ _ _ hn _ => exact plan_node hn (.root q) rfl (.root _) (.inl hf)


lemma ordinary_suffix {q r : SurfPos} (h : Ordinary q r) : r.chars <:+ q.chars := by
  cases h with
  | tag h _ => exact scNsTagProperty_suffix h
  | anchor h => exact scNsAnchorProperty_suffix h
  | alias h _ => exact scNsAliasNode_suffix h
  | singleQuote h _ _ => exact scSingleQuoted_suffix h
  | doubleQuote h _ => exact scDoubleQuoted_suffix h
  | flowSeq h _ _ _ => exact tFlowSequence_suffix h
  | flowMap h _ _ _ => exact tFlowMapping_suffix h

lemma piece_suffix {q r : SurfPos} (h : Piece q r) : r.chars <:+ q.chars := by
  cases h with
  | trivia h _ => exact h
  | other h => exact ordinary_suffix h
  | dash h _ | question h _ | colon _ _ h _ => exact glit_suffix h
  | literal _ _ h _ => exact sclLiteral_suffix h
  | folded _ _ h _ => exact sclFolded_suffix h
  | plainKey h _ => exact snsPlainOneLine_suffix h
  | plainNode _ _ h _ _ => exact snsPlainMultiLine_suffix h

lemma piece_balanced {q r : SurfPos} (h : Piece q r) (hn : skipSep q≠skipSep r) :
    Balanced false .quiet .any .any q r none := by
  cases h with
  | trivia _ hs => exact (hn hs).elim
  | other h => exact ordinary_balanced h
  | dash h _ => exact bcast (oneDash (.dash h))
  | question h _ => exact bcast (oneQuestionBlock (.question h (.inl rfl)))
  | colon _ _ h _ => exact bcast (blockColon (.colon h (.inl rfl)))
  | literal _ _ h he => exact bcast (oneOutside (.literal h he))
  | folded _ _ h he => exact bcast (oneOutside (.folded h he))
  | plainKey h _ => exact bcast (onePlain (.plain (n:=0) (c:=.blockKey) h rfl (by intro h; cases h)))
  | plainNode o _ h _ _ => exact bcast (onePlain (.plain (n:=o.floor) (c:=.flowOut) h rfl (by intro h; cases h)))

open L4YAML.Tests.Guards.OwedSeedPrice (behindMark)
open L4YAML.Tests.Guards.GrammarAtomicPlan (explicit_blank comments_blank)

inductive DocumentPiece : SurfPos → SurfPos → Prop where
  | trivia {q r} : r.chars <:+ q.chars → skipSep q=skipSep r → DocumentPiece q r
  | directive {q r} : SLDirective q r → DocumentPiece q r
  | start {q r} : SCDirectivesEnd q r → r.chars.head?.all isBlankBool=true → DocumentPiece q r
  | finish {q r} : SCDocumentEnd q r → r.chars.head?.all isBlankBool=true → DocumentPiece q r
  | body {q r ev} : TLBareDocument q r ev → DocFollow (skipSep r) → Plan q r → DocumentPiece q r

abbrev StreamPlan := GStar DocumentPiece

lemma directives_tail {q r : SurfPos} {ev : List Event} (h : TStar TLOtherDirective q r ev) :
    StreamPlan q r := by
  induction h with
  | nil => exact .nil _
  | cons _ _ _ _ _ hd _ ih => exact .cons _ _ _ (.directive hd.1.1) ih

lemma directives {q r : SurfPos} {ev : List Event} (h : TLDirectiveRun q r ev) :
    StreamPlan q r := by
  cases h with
  | plain _ _ _ hp =>
    cases hp with | mk _ _ _ _ _ hd hr => exact .cons _ _ _ (.directive hd.1.1) (directives_tail hr)
  | yaml _ _ _ _ _ _ _ h1 h2 h3 =>
    exact L4YAML.Proofs.Serialization.TraceOf.gstar_append (directives_tail h1)
      (.cons _ _ _ (.directive h2.1.1) (directives_tail h3))

lemma explicit_body {q r : SurfPos} {ev : List Event} (h : TLExplicitBody q r ev)
    (hf : DocFollow (skipSep r)) : StreamPlan q r := by
  rcases body_cases h with h | ⟨h,_⟩
  · exact .cons _ _ _ (.body h hf (bare_document_owner_plan h hf)) (.nil _)
  · exact .cons _ _ _ (.trivia (sslComments_suffix h) (sslComments_skip h)) (.nil _)

lemma explicit_doc {q r : SurfPos} {ev : List Event} (h : TLExplicitDocument q r ev)
    (hf : DocFollow (skipSep r)) : StreamPlan q r := by
  cases h with
  | withContent _ m _ _ hm hb =>
    have hcol : m.col≠0 := by cases hm; simp
    exact .cons _ _ _ (.start hm (explicit_blank hb hcol)) (explicit_body hb hf)

lemma any_document {q r : SurfPos} {ev : List Event} (h : TLAnyDocument q r ev)
    (hf : DocFollow (skipSep r)) : StreamPlan q r := by
  cases h with
  | bare _ _ _ h => exact .cons _ _ _ (.body h hf (bare_document_owner_plan h hf)) (.nil _)
  | explicit _ _ _ h => exact explicit_doc h hf
  | directive _ _ _ h =>
    cases h with
    | mk _ _ s₂ _ _ _ hr hm hb =>
      have hc : s₂.col≠0 := by cases hm; simp
      exact L4YAML.Proofs.Serialization.TraceOf.gstar_append (directives hr)
        (.cons _ _ _ (.start hm (explicit_blank hb hc)) (explicit_body hb hf))

lemma comment_piece {q r : SurfPos} (h : SLComment q r) : DocumentPiece q r :=
  .trivia (slComment_suffix h) (slComment_skip h)

lemma stream_suffix {q r : SurfPos} {ev : List Event} (h : TLDocumentSuffix q r ev) : StreamPlan q r := by
  cases h with
  | mk _ m _ hm hs =>
    have hc : m.col≠0 := by cases hm; simp
    exact .cons _ _ _ (.finish hm (comments_blank hs hc))
      (.cons _ _ _ (.trivia (sslComments_suffix hs) (sslComments_skip hs)) (.nil _))

lemma stream_chain_plan {flag : Bool} {q r : SurfPos} {ev : List Event} (h : Chain flag q r ev)
    (hf : r.chars=[]) : StreamPlan q r := by
  induction h with
  | nil => exact .nil _
  | skip _ _ _ _ _ hc _ ih => exact .cons _ _ _ (comment_piece hc) (ih hf)
  | suffix _ _ _ _ _ _ hs _ ih => exact L4YAML.Proofs.Serialization.TraceOf.gstar_append (stream_suffix hs) (ih hf)
  | explicit _ _ _ _ _ _ hx ht ih =>
    exact L4YAML.Proofs.Serialization.TraceOf.gstar_append (explicit_doc hx (chain_follow ht rfl hf)) (ih hf)
  | doc _ _ _ _ _ hd ht ih =>
    exact L4YAML.Proofs.Serialization.TraceOf.gstar_append (any_document hd (chain_follow ht rfl hf)) (ih hf)

theorem original_stream_owner_plan {i : String} {ev : List Event} (h : TraceOf i ev) :
    ∃ col, StreamPlan (behindMark i.toList) ⟨[],col⟩ := by
  obtain ⟨col,ht⟩ := h
  obtain ⟨s₀,hpre,k⟩ := stream_chain ht
  have hch := k (.nil false _)
  have hm := L4YAML.Tests.Guards.OwedSeedClosure.seed_mark _ _ _ _ hpre hch rfl
  exact ⟨col,L4YAML.Proofs.Serialization.TraceOf.gstar_append
    (gstar_mono (fun _ _ h => comment_piece h) hm) (stream_chain_plan hch rfl)⟩

#print axioms original_stream_owner_plan
#print axioms bare_document_owner_plan
end L4YAML.Tests.Guards.GrammarBlockOwnerPlan
