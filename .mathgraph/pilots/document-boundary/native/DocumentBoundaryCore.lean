import L4YAML.Proofs.Serialization.TraceOf.Document
import L4YAML.Proofs.Serialization.TraceOf.UniqueFlow

/-! Item 563. Every annotated derivation of the two-line witness has the
same events. Restricting the unsuffixed document slot to an explicit document
excludes the whole input. All leaf and node productions are upstream's. -/
namespace DocumentBoundary
open L4YAML L4YAML.Surface L4YAML.Proofs.SurfaceSpan
open L4YAML.Proofs.Serialization.SerializationWellFormed
open L4YAML.Proofs.Serialization.TraceOf
def twoLines := "&a\n*a"
def events : List Event := [.defineAnchor "a", .useAlias "a"]

inductive Phase where | initial | middle | final
def rest : Phase → List Char
  | .initial => ['&','a','\n','*','a']
  | .middle => ['*','a']
  | .final => []
def past : Phase → List Event
  | .initial => []
  | .middle => [.defineAnchor "a"]
  | .final => events

def Inside (s : SurfPos) := s.chars <:+ twoLines.toList
structure At (i : Phase) (s : SurfPos) : Prop where
  inside : Inside s
  chars : (skipSep s).chars = rest i

private lemma At.advance {i s t} (h : At i s) (hs : t.chars <:+ s.chars)
    (eq : skipSep s = skipSep t) : At i t :=
  ⟨hs.trans h.inside, eq ▸ h.chars⟩

private lemma absent {ch : Char} {xs : List Char} {col : Nat}
    (inside : Inside ⟨ch :: xs, col⟩) (outside : ch ∉ twoLines.toList) : False :=
  outside (inside.subset (List.mem_cons_self ..))

private lemma noLit {s t ch} (h : Inside s) (bad : ch ∉ twoLines.toList)
    (lit : GLit ch s t) : False := by cases lit; exact absent h bad

private lemma noTag {s t ev} (h : Inside s) (tag : TCNsTagProperty s t ev) : False := by
  obtain ⟨r, c, rfl⟩ := tag_head tag.1
  exact absent h (by decide)

private lemma noContent {i n c s t ev} (atS : At i s) (node : TFlowContent n c s t ev) : False := by
  have head := content_head node
  have eq := atS.chars
  rw [skipSep_stop (contentHead_sepStop head)] at eq
  obtain ⟨ch, r, col, rfl, hstar, hamp, _⟩ := contentHead_facts head
  cases i <;> simp [rest] at eq <;> grind

inductive Edge : Phase → Phase → List Event → Prop where
  | same (i) : Edge i i []
  | anchor : Edge .initial .middle [.defineAnchor "a"]
  | alias : Edge .middle .final [.useAlias "a"]

lemma edgeEvents {i j ev} (h : Edge i j ev) : past i ++ ev = past j := by
  cases h with
  | same => simp
  | anchor | alias => rfl

def One (i : Phase) (t : SurfPos) (ev : List Event) :=
  ∃ j, At j t ∧ Edge i j ev

private lemma anchorStep {i s t ev} (atS : At i s) (a : TCNsAnchorProperty s t ev) :
    One i t ev := by
  obtain ⟨surf, he⟩ := a
  obtain ⟨r, col, rfl⟩ := anchor_head surf
  have hx := atS.chars
  change '&' :: r = rest i at hx
  cases i <;> simp [rest] at hx
  subst r
  let dest : SurfPos := ⟨['\n','*','a'], col + 2⟩
  have exemplar : SCNsAnchorProperty ⟨['&','a','\n','*','a'], col⟩ dest :=
    .mk _ col _ (.mk _ _ _ (.mk 'a' _ _ (by unfold isNsAnchorChar isNsChar; decide)) (.nil _))
      (gnot_of_head (by intro c r k h; dsimp [dest] at h; cases h; unfold isNsAnchorChar isNsChar; decide))
  have ht := anchor_det surf exemplar
  subst t
  exact ⟨.middle, ⟨(scNsAnchorProperty_suffix exemplar).trans atS.inside, rfl⟩, he ▸ Edge.anchor⟩

private lemma aliasStep {i s t ev} (atS : At i s) (a : TCNsAliasNode s t ev) :
    One i t ev := by
  obtain ⟨surf, he⟩ := a
  obtain ⟨r, col, rfl⟩ := alias_head surf
  have hx := atS.chars
  change '*' :: r = rest i at hx
  cases i <;> simp [rest] at hx
  subst r
  let dest : SurfPos := ⟨[], col + 2⟩
  have exemplar : SCNsAliasNode ⟨['*','a'], col⟩ dest :=
    .mk _ col _ (.mk _ _ _ (.mk 'a' _ _ (by unfold isNsAnchorChar isNsChar; decide)) (.nil _))
      (gnot_of_head (by intro c r k h; dsimp [dest] at h; cases h))
  have ht := alias_det surf exemplar
  subst t
  exact ⟨.final, ⟨(scNsAliasNode_suffix exemplar).trans atS.inside, rfl⟩, he ▸ Edge.alias⟩

private lemma propsStep {i n c s t ev} (atS : At i s) (p : TCNsProperties n c s t ev) :
    One i t ev := by
  cases p with
  | tagFirst _ _ _ _ _ tag _ => exact (noTag atS.inside tag).elim
  | anchorFirst _ _ _ _ _ a opt =>
    cases opt with
    | none => simpa using anchorStep atS a
    | some _ _ _ seq =>
      obtain ⟨_, _, _, _, _, sep, tag⟩ := seq
      exact (noTag ((sSeparate_suffix sep.1).trans ((scNsAnchorProperty_suffix a.1).trans atS.inside)) tag).elim

private lemma flowStep {i n c s t ev} (atS : At i s) (node : TFlowNode n c s t ev) :
    One i t ev := by
  cases node with
  | alias _ _ _ _ _ a => exact aliasStep atS a
  | content _ _ _ _ _ hc => exact (noContent atS hc).elim
  | propsEmpty _ _ _ _ _ p => exact propsStep atS p
  | propsContent _ _ _ _ _ _ _ _ p sep hc =>
    obtain ⟨j, atP, _⟩ := propsStep atS p
    exact (noContent (atP.advance (sSeparate_suffix sep) (sep_skip sep)) hc).elim

private lemma keySuffix {s t ev} (h : TImplicitKey s t ev) : t.chars <:+ s.chars := by
  cases h with
  | jsonKey _ _ _ _ node sep => exact (gopt_suffix (fun _ _ h => sSeparateInLine_suffix h) sep).trans (tFlowNode_suffix node)
  | yamlKey _ _ _ node sep => exact (gopt_suffix (fun _ _ h => sSeparateInLine_suffix h) sep).trans (snsPlain_suffix node)

private lemma noMap {n s t ev} (inside : Inside s) (entries : TBlockMapEntries n s t ev) : False := by
  have noEntry : ∀ {p q e}, Inside p → TBlockMapEntry n p q e → False := by
    intro p q e hp entry
    cases entry with
    | implicitKeyNode _ _ _ _ _ _ _ key lit _ | implicitKeyEmpty _ _ _ _ _ _ key lit _ =>
      exact noLit ((keySuffix key).trans hp) (by decide) lit
    | explicit _ _ _ _ _ _ _ _ _ lit _ _ _ _ | explicitEmpty _ _ _ _ _ lit _
    | emptyKeyNode _ _ _ _ _ lit _ | emptyKeyEmpty _ _ _ _ lit _ => exact noLit hp (by decide) lit
  cases entries with
  | single _ _ _ _ _ ind entry | cons _ _ _ _ _ _ _ ind entry _ =>
    exact noEntry ((sIndent_suffix ind).trans inside) entry

private lemma noSeq {n s t ev} (inside : Inside s) (entries : TBlockSeqEntries n s t ev) : False := by
  cases entries with
  | single _ _ _ _ _ _ _ ind lit _ _ | cons _ _ _ _ _ _ _ _ ind lit _ _ _ =>
    exact noLit ((sIndent_suffix ind).trans inside) (by decide) lit

private lemma beforeScalar {n c s t ev}
    (h : TOpt (TSeq (TCNsProperties n c) (Lift (SSeparate n c))) s t ev) : t.chars <:+ s.chars := by
  cases h with
  | none => exact List.suffix_refl _
  | some _ _ _ seq =>
    obtain ⟨_, _, _, _, _, p, sep⟩ := seq
    exact (sSeparate_suffix sep.1).trans (tprops_suffix p)

private lemma beforeCollection {n c s t ev}
    (h : TOpt (TSeq (Lift (SSeparate n c)) (TCNsProperties n c)) s t ev) : t.chars <:+ s.chars := by
  cases h with
  | none => exact List.suffix_refl _
  | some _ _ _ seq =>
    obtain ⟨_, _, _, _, _, sep, p⟩ := seq
    exact (tprops_suffix p).trans (sSeparate_suffix sep.1)

private lemma blockStep {i n c s t ev} (atS : At i s) (node : TBlockNode n c s t ev) : One i t ev := by
  cases node with
  | blockLiteral _ _ _ _ _ _ _ sep p lit =>
    cases lit
    exact (absent ((beforeScalar p).trans ((sSeparate_suffix sep).trans atS.inside)) (by decide)).elim
  | blockFolded _ _ _ _ _ _ _ sep p lit =>
    cases lit
    exact (absent ((beforeScalar p).trans ((sSeparate_suffix sep).trans atS.inside)) (by decide)).elim
  | blockSeq _ _ _ _ _ _ _ _ _ p comments col =>
    exact (noSeq ((sslComments_suffix comments).trans ((beforeCollection p).trans atS.inside)) col).elim
  | blockMap _ _ _ _ _ _ _ _ _ p comments col =>
    exact (noMap ((sslComments_suffix comments).trans ((beforeCollection p).trans atS.inside)) col).elim
  | flowInBlock _ _ _ _ _ _ _ sep flow comments =>
    obtain ⟨j, atF, edge⟩ := flowStep (atS.advance (sSeparate_suffix sep) (sep_skip sep)) flow
    exact ⟨j, atF.advance (sslComments_suffix comments) (sslComments_skip comments), edge⟩
  | emptyNode _ _ _ _ comments =>
    exact ⟨i, atS.advance (sslComments_suffix comments) (sslComments_skip comments), .same _⟩

lemma prefixes {i s t} (a : At i s) (h : GStar SLDocumentPrefix s t) : At i t := by
  induction h with
  | nil => exact a
  | cons _ _ _ p _ ih =>
    apply ih
    cases p with
    | comments _ _ cs =>
      exact a.advance (gstar_suffix (fun _ _ h => slComment_suffix h) cs) (gstar_slComment_skip cs)
    | bom => exact (absent a.inside (by decide)).elim

private lemma noExplicit {s t ev} (a : Inside s) (doc : TLExplicitDocument s t ev) : False := by
  cases doc with
  | withContent _ _ _ _ marker _ =>
    cases marker; exact absent a (by decide)

private lemma noSuffix {s t ev} (a : Inside s) (h : TLDocumentSuffix s t ev) : False := by
  cases h with
  | mk _ _ _ marker _ => cases marker; exact absent a (by decide)

lemma noSuffixPlus {s t ev} (a : Inside s) (h : TPlus TLDocumentSuffix s t ev) : False := by
  cases h with | mk _ _ _ _ _ first _ => exact noSuffix a first

lemma suffixStar {s t ev} (a : Inside s) (h : TStar TLDocumentSuffix s t ev) : t = s ∧ ev = [] := by
  cases h with
  | nil => exact ⟨rfl,rfl⟩
  | cons _ _ _ _ _ first _ => exact (noSuffix a first).elim

lemma anyStep {i s t ev} (a : At i s) (h : TOpt TLAnyDocument s t ev) : One i t ev := by
  cases h with
  | none => exact ⟨i,a,.same _⟩
  | some _ _ _ doc =>
    cases doc with
    | bare _ _ _ bare => cases bare with | mk _ _ _ node => exact blockStep a node
    | explicit _ _ _ ex => exact (noExplicit a.inside ex).elim
    | directive _ _ _ dir =>
      cases dir with | mk _ _ _ _ _ _ dirs _ _ =>
        cases dirs with | mk _ _ _ _ _ first _ =>
          have hd := first.1
          cases hd <;> exact (absent a.inside (by decide)).elim

lemma entrance : At .initial ⟨twoLines.toList,0⟩ := ⟨List.suffix_refl _, rfl⟩

/-- The upstream annotated stream with only one changed premise: the unsuffixed
    continuation takes an optional explicit document as in YAML 1.2.2 §9.2 [211]. -/
inductive StrictStream : TRel where
  | single {s p d t e f} : GStar SLDocumentPrefix s p → TOpt TLAnyDocument p d e →
      TStar TLDocumentSuffix d t f → StrictStream s t (e ++ f)
  | suffixContinue {s a b c d t e f g k} : StrictStream s a e → TPlus TLDocumentSuffix a b f →
      GStar SLDocumentPrefix b c → TOpt TLAnyDocument c d g → TStar TLDocumentSuffix d t k →
      StrictStream s t (e ++ f ++ g ++ k)
  | implicitContinue {s a b c t e f g} : StrictStream s a e → GStar SLDocumentPrefix a b →
      TOpt TLExplicitDocument b c f → TStar TLDocumentSuffix c t g → StrictStream s t (e ++ f ++ g)

def StrictTrace (s : String) (ev : List Event) : Prop := ∃ col, StrictStream ⟨s.toList,0⟩ ⟨[],col⟩ ev

private lemma strictBudget {s t ev} (h : StrictStream s t ev) {i} (a : At i s) : One i t ev := by
  induction h with
  | single pre doc tail =>
    obtain ⟨j,b,edge⟩ := anyStep (prefixes a pre) doc
    obtain ⟨rfl,rfl⟩ := suffixStar b.inside tail
    simpa using (show One _ _ _ from ⟨j,b,edge⟩)
  | suffixContinue _ suff _ _ _ ih =>
    obtain ⟨_,b,_⟩ := ih a
    exact (noSuffixPlus b.inside suff).elim
  | implicitContinue _ pre doc tail ih =>
    obtain ⟨j,b,edge⟩ := ih a
    have c := prefixes b pre
    cases doc with
    | none =>
      obtain ⟨rfl,rfl⟩ := suffixStar c.inside tail
      simpa using (show One _ _ _ from ⟨j,c,edge⟩)
    | some _ _ _ ex => exact (noExplicit c.inside ex).elim

/-- The repaired relation has no whole-input derivation at all on the witness. -/
lemma rejectsEveryDerivation (ev : List Event) : ¬ StrictTrace twoLines ev := by
  rintro ⟨col,stream⟩
  obtain ⟨j,b,edge⟩ := strictBudget stream entrance
  have endEq : [] = rest j := b.chars
  cases edge <;> simp [rest] at endEq


end DocumentBoundary
