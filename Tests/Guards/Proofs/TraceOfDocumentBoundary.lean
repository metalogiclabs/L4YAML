module
public import L4YAML.Proofs.Serialization.TraceOf.Converse
public import L4YAML.Proofs.Serialization.TraceOf.UniqueFlow
public meta import L4YAML.Proofs.Serialization.TraceOf.Converse
public meta import L4YAML.Proofs.Serialization.TraceOf.UniqueFlow

/-! # Item 563, the annotated [211] boundary
On the five-character witness the only possible node transitions, after skipping
separators, are an empty transition, the one anchor, or the one alias. No suffix
or explicit document can start anywhere in those bytes. The unsuffixed stream
therefore carries at most one such node. The positive controls exercise the
explicit continuation, a bare node after a suffix, and an alias inside a sequence.
-/
namespace L4YAML.Tests.Guards.TraceOfDocumentBoundary
open L4YAML.Scanner L4YAML.TokenParser
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge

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

private lemma strictBudget {s t ev} (h : TLYamlStream s t ev) {i} (a : At i s) : One i t ev := by
  induction h with
  | single _ _ _ _ _ _ pre doc tail =>
    obtain ⟨j,b,edge⟩ := anyStep (prefixes a pre) doc
    obtain ⟨rfl,rfl⟩ := suffixStar b.inside tail
    simpa using (show One _ _ _ from ⟨j,b,edge⟩)
  | suffixContinue _ _ _ _ _ _ _ _ _ _ _ suff _ _ _ ih =>
    obtain ⟨_,b,_⟩ := ih a
    exact (noSuffixPlus b.inside suff).elim
  | implicitContinue _ _ _ _ _ _ _ _ _ pre doc tail ih =>
    obtain ⟨j,b,edge⟩ := ih a
    have c := prefixes b pre
    cases doc with
    | none =>
      obtain ⟨rfl,rfl⟩ := suffixStar c.inside tail
      simpa using (show One _ _ _ from ⟨j,c,edge⟩)
    | some _ _ _ ex => exact (noExplicit c.inside ex).elim

lemma noTrace (ev : List Event) : ¬ TraceOf twoLines ev := by
  rintro ⟨col, stream⟩
  obtain ⟨j, pos, edge⟩ := strictBudget stream entrance
  have endEq : [] = rest j := pos.chars
  cases edge <;> simp [rest] at endEq

lemma stillScans : ∃ ts, scan twoLines = .ok ts := by
  have successful : (match scan twoLines with | .ok _ => true | .error _ => false) = true := by decide +kernel
  cases hx : scan twoLines with
  | ok ts => exact ⟨ts,rfl⟩
  | error e => rw [hx] at successful; contradiction

/-- Without a membership premise, the universal scanner-to-trace claim is now false. -/
lemma noScanTraceGap : ¬ ∃ B F, ScanTraceGap B F twoLines := by
  rintro ⟨B,F,g⟩
  obtain ⟨ts, h⟩ := stillScans
  exact noTrace _ (scan_trace_of_gap _ _ g h)

lemma patchedTraceWellFormed : TraceWellFormed twoLines := fun ev h => (noTrace ev h).elim

private lemma endComments (col : Nat) : SSLComments ⟨[],col⟩ ⟨[],col⟩ :=
  .withComment _ _ _ (.noSep _ _ (.eof _)) (.nil _)

private lemma breakComments (rest : List Char) (col : Nat) :
    SSLComments ⟨'\n' :: rest,col⟩ ⟨rest,0⟩ :=
  .withComment _ _ _ (.noSep _ _ (.break _ _ (.lf _ _))) (.nil _)

private lemma anchorProp {n c} (rest : List Char) (col : Nat)
    (stop : ∀ ch tail, rest = ch :: tail → ¬ isNsAnchorChar ch) :
    TCNsProperties n c ⟨'&' :: 'a' :: rest,col⟩ ⟨rest,col+2⟩ [.defineAnchor "a"] := by
  apply TCNsProperties.anchorFirst _ _ _ [.defineAnchor "a"] [] _ (.none _)
  refine ⟨.mk _ col _ (.mk _ _ _ (.mk 'a' _ _ (by unfold isNsAnchorChar isNsChar; decide)) (.nil _))
      (gnot_of_head ?_), ?_⟩
  · intro ch tail k h; exact stop ch tail (congrArg SurfPos.chars h)
  · have count : rest.length + 1 + 1 - rest.length = 2 := by omega
    change [Event.defineAnchor "a"] = anchorEvents (('&' :: 'a' :: rest).take (rest.length + 1 + 1 - rest.length))
    rw [count]
    rfl

private lemma bareAnchor {rest : List Char} {endPos : SurfPos}
    (stop : ∀ ch tail, rest = ch :: tail → ¬ isNsAnchorChar ch)
    (hc : SSLComments ⟨rest,2⟩ endPos) :
    TLAnyDocument ⟨'&' :: 'a' :: rest,0⟩ endPos [.defineAnchor "a"] :=
  .bare _ _ _ (.mk _ _ _ (.flowInBlock _ _ _ _ _ _ _ (.inline _ _ _ (.startOfLine _))
    (.propsEmpty _ _ _ _ _ (anchorProp _ _ stop)) hc))

private lemma afterLF (r : List Char) : ∀ ch tail, '\n' :: r = ch :: tail → ¬ isNsAnchorChar ch := by
  intro ch tail h; cases h; unfold isNsAnchorChar isNsChar; decide

private lemma firstAnchor (r : List Char) : TLYamlStream ⟨'&'::'a'::'\n'::r,0⟩ ⟨r,0⟩ [.defineAnchor "a"] :=
  .single _ _ _ _ [.defineAnchor "a"] [] (.nil _) (.some _ _ _ (bareAnchor (afterLF _) (breakComments _ _))) (.nil _)

/-- No closing marker before an explicit, empty second document. -/
lemma explicitSecond : TraceOf "&a\n---" [.defineAnchor "a",.beginDocument] :=
  ⟨3, .implicitContinue _ _ _ _ _ [.defineAnchor "a"] [.beginDocument] [] (firstAnchor _) (.nil _)
    (.some _ _ _ (.withContent _ _ _ [] (.mk _) (.right _ _ _ (.mk _ _ _ [] []
      ⟨.mk _,rfl⟩ ⟨endComments _,rfl⟩)))) (.nil _)⟩

/-- A closing marker permits a bare second document. -/
lemma bareAfterSuffix : TraceOf "&a\n...\n&a" [.defineAnchor "a",.endDocument,.defineAnchor "a"] :=
  ⟨2, .suffixContinue _ _ _ _ _ _ [.defineAnchor "a"] [.endDocument] [.defineAnchor "a"] []
    (firstAnchor _) (TPlus.mk _ _ _ _ [] (TLDocumentSuffix.mk _ _ _ (SCDocumentEnd.mk _) (breakComments _ _)) (.nil _))
    (.nil _) (.some _ _ _ (bareAnchor (by intro ch tail h; cases h) (endComments _))) (.nil _)⟩

/-- A single anchored sequence still contains its alias in the same document. -/
lemma sameEventsInFlow : TraceOf "&a [*a]" events := by
  let a : SurfPos := ⟨"&a [*a]".toList,0⟩
  let space : SurfPos := ⟨" [*a]".toList,2⟩
  let bracket : SurfPos := ⟨"[*a]".toList,3⟩
  let alias : SurfPos := ⟨"*a]".toList,4⟩
  let close : SurfPos := ⟨[']'],6⟩
  let donePos : SurfPos := ⟨[],7⟩
  have ap : TCNsProperties 0 .flowOut a space [.defineAnchor "a"] :=
    anchorProp _ _ (by intro ch tail h; cases h; unfold isNsAnchorChar isNsChar; decide)
  have al : TCNsAliasNode alias close [.useAlias "a"] :=
    ⟨.mk _ 4 _ (.mk _ _ _ (.mk 'a' _ _ (by unfold isNsAnchorChar isNsChar; decide)) (.nil _))
      (gnot_of_head (by intro c r k h; dsimp [close] at h; cases h; unfold isNsAnchorChar isNsChar; decide)),rfl⟩
  have seq : TFlowSequence 0 .flowOut bracket donePos [.useAlias "a"] :=
    .nonempty _ _ _ _ _ _ _ _ (.mk _ _) (.none _)
      (.single _ _ _ _ _ _ (.node _ _ _ _ _ (.alias _ _ _ _ _ al)) (.none _)) (.mk _ _)
  have node : TBlockNode 0 .blockIn a donePos events :=
    .flowInBlock _ _ a a donePos donePos _ (.inline _ _ _ (.startOfLine _))
      (.propsContent _ _ a space bracket donePos [.defineAnchor "a"] [.useAlias "a"] ap
        (.inline _ _ _ (.whites _ _ (.mk _ _ _ (.space _ _) (.nil _)))) (.flowSeq _ _ _ _ _ seq)) (endComments _)
  exact ⟨7,.single _ _ _ _ events [] (.nil _) (.some _ _ _ (.bare _ _ _ (.mk _ _ _ node))) (.nil _)⟩

-- The parser independently accepts all three controls, with their document counts.
#guard
    (["&a\n---", "&a\n...\n&a", "&a [*a]"].map fun text =>
      (parseYaml text).toOption.map Array.size) == [some 2,some 2,some 1]

end L4YAML.Tests.Guards.TraceOfDocumentBoundary
