import Tests.Guards.Proofs.ParserShape.TokenLines
import Tests.Guards.Proofs.ParserShape.ParserFloor
import Tests.Guards.Proofs.ParserShape.TrailingFrontier
open L4YAML L4YAML.Scanner L4YAML.TokenParser
open L4YAML.Proofs.Serialization.ParseCheckFrom
open L4YAML.Proofs.ScannerPlainScalarValid
open L4YAML.Tests.Guards.PositionalStepFacts
open L4YAML.Tests.Guards.TokenLines
open L4YAML.Tests.Guards.TrailingFrontier
open L4YAML.Tests.Guards.ParserFloor
open L4YAML.Tests.Guards.EntrySiteClosure
namespace L4YAML.Tests.Guards.KeySiteCoordinateReduction

lemma ordered_get {ts : Array PT} (h : OrderedLines ts) {i j : Nat}
    (hi : i < ts.size) (hj : j < ts.size) (hle : i ≤ j) :
    ts[i].pos.line ≤ ts[j].pos.line :=
  h i j hle _ _ (by simp [lineAt,Array.getElem?_eq_getElem hi])
    (by simp [lineAt,Array.getElem?_eq_getElem hj])

lemma peekPos_eq {p : ParseState} (h : p.pos < p.tokens.size) :
    p.peekPos?.getD {offset:=0,line:=0,col:=0} = p.tokens[p.pos].pos := by
  simp [ParseState.peekPos?,h,getElem!_pos]

/-- A successfully parsed block key followed by its value has immutable
token storage, forward cursor progress, and depth zero at the value. -/
lemma key_span {ts : Array PT} {p q : ParseState} {fuel : Nat} {key : YamlValue}
    (ht : p.tokens = ts) (hp : p.peek? = some .key)
    (hz : flowNesting ts p.pos = 0)
    (h : (if keyHas p then parseNode p.advance fuel else .ok (emptyNode,p.advance)) = .ok (key,q)) :
    q.tokens = ts ∧ p.pos < q.pos ∧ flowNesting ts q.pos = 0 := by
  have hspan : Span p p.advance := Span.advance_neutral hp rfl
  have hs : Span p q := by
    split at h
    · exact Span.trans hspan (parseNode_floor _ _ _ _ h)
    · cases h; exact hspan
  exact ⟨hs.1.trans ht,by
    have hpos := hs.2.1
    have hi : p.advance.pos ≤ q.pos := by
      split at h
      · exact (parseNode_floor _ _ _ _ h).2.1
      · cases h; exact Nat.le_refl _
    change p.pos+1 ≤ q.pos at hi
    omega,by rwa [←ht,hs.2.2.1,ht]⟩

/-- If a block opener after a parsed key's value is on the key line,
the key, its value colon and the opener are all on that same line.
Conversely, a property on a different line from the value is strictly
later, never earlier. This is a proof over exact filtered scanner tokens. -/
lemma key_value_line_order {input : String} {ts : Array PT} {p q : ParseState}
    {fuel : Nat} {key : YamlValue}
    (hs : scanFiltered input = .ok ts) (ht : p.tokens = ts)
    (hp : p.peek? = some .key) (hz : flowNesting ts p.pos = 0)
    (h : (if keyHas p then parseNode p.advance fuel else .ok (emptyNode,p.advance)) = .ok (key,q))
    (hv : q.peek? = some .value) :
    (p.peekPos?.getD {offset:=0,line:=0,col:=0}).line ≤ valueLine q.advance ∧
    (∀ i, q.advance.pos ≤ i → i < q.advance.tokens.size →
      valueLine q.advance ≤ q.advance.tokens[i]!.pos.line) := by
  obtain ⟨hqt,hpq,_⟩ := key_span ht hp hz h
  have hpi := pos_lt_of_peek hp
  have hqi := pos_lt_of_peek hv
  have hpi' : p.pos < ts.size := by rwa [←ht]
  have hqi' : q.pos < ts.size := by rwa [←hqt]
  have hvl : valueLine q.advance = ts[q.pos].pos.line := by
    unfold valueLine
    simp only [ParseState.advance,Nat.zero_lt_succ,↓reduceIte,Nat.add_sub_cancel]
    rw [hqt,getElem!_pos ts _ hqi']
  have hkl : (p.peekPos?.getD {offset:=0,line:=0,col:=0}).line = ts[p.pos].pos.line := by
    rw [peekPos_eq hpi]; simpa [ht]
  have ho := ordered_filtered hs
  refine ⟨by rw [hkl,hvl]; exact ordered_get ho hpi' hqi' (by omega),?_⟩
  intro i hlo hhi
  have hb : i < ts.size := by simpa [ParseState.advance,hqt] using hhi
  rw [hvl]
  change ts[q.pos].pos.line ≤ q.tokens[i]!.pos.line
  rw [hqt,getElem!_pos ts i hb]
  exact ordered_get ho hqi' hb (by change q.pos+1 ≤ i at hlo; omega)

/-- No sub-proof needs to rule out a property earlier than its value or a
block opener on a distinct key/value line. These cases are discharged by
the scanner's universal order of source coordinates. -/
def LocalSites (ts : Array PT) : Prop :=
  ∀ (p : ParseState) (fuel : Nat) (key : YamlValue) (q : ParseState),
    p.tokens = ts → p.peek? = some .key → flowNesting ts p.pos = 0 →
    (if keyHas p then parseNode p.advance fuel else .ok (emptyNode,p.advance)) = .ok (key,q) →
    q.peek? = some .value →
    (∀ i, q.advance.pos ≤ i → i < min (q.advance.pos+2) q.advance.tokens.size →
      (∀ j, q.advance.pos ≤ j → j < i → q.advance.tokens[j]!.val.isNodeProperty = true) →
      q.advance.tokens[i]!.val.isNodeProperty = true →
      valueLine q.advance < q.advance.tokens[i]!.pos.line →
      (p.peekPos?.getD {offset:=0,line:=0,col:=0}).col < q.advance.tokens[i]!.pos.col) ∧
    (keyHas p = true →
      (p.peekPos?.getD {offset:=0,line:=0,col:=0}).line = valueLine q.advance →
      (q.advance.peek? = some .blockSequenceStart ∨ q.advance.peek? = some .blockMappingStart) →
      (q.advance.peekPos?.getD {offset:=0,line:=0,col:=0}).line ≠ valueLine q.advance)

lemma key_sites_of_local {input : String} {ts : Array PT}
    (hs : scanFiltered input = .ok ts) (hl : LocalSites ts) : KeyValueSites ts := by
  intro p fuel key q ht hp hz h hv
  obtain ⟨hprop,hblock⟩ := hl p fuel key q ht hp hz h hv
  obtain ⟨hkl,hord⟩ := key_value_line_order hs ht hp hz h hv
  constructor
  · intro i hi hj hpre hprop'
    have hle := hord i hi (by omega)
    by_cases he : q.advance.tokens[i]!.pos.line = valueLine q.advance
    · exact .inl he
    · exact .inr (hprop i hi hj hpre hprop' (by omega))
  · intro hkc hb he
    have hqpos : q.advance.pos < q.advance.tokens.size := by
      rcases hb with hb | hb <;> exact pos_lt_of_peek hb
    have hbl := hord q.advance.pos (Nat.le_refl _) hqpos
    have hkline : (q.advance.peekPos?.getD {offset:=0,line:=0,col:=0}).line =
      q.advance.tokens[q.advance.pos]!.pos.line := by
      rw [peekPos_eq hqpos,getElem!_pos q.advance.tokens q.advance.pos hqpos]
    have hsame : (p.peekPos?.getD {offset:=0,line:=0,col:=0}).line = valueLine q.advance := by omega
    exact hblock hkc hsame hb (by omega)

lemma local_of_key_sites {ts : Array PT} (hs : KeyValueSites ts) : LocalSites ts := by
  intro p fuel key q ht hp hz h hv
  obtain ⟨hprop,hblock⟩ := hs p fuel key q ht hp hz h hv
  constructor
  · intro i hi hj hpre hpr hl
    rcases hprop i hi hj hpre hpr with he | he
    · omega
    · exact he
  · intro hkc he hb he'
    exact hblock hkc hb (he'.trans he.symm)

lemma local_iff_key_sites {input : String} {ts : Array PT}
    (hs : scanFiltered input = .ok ts) : LocalSites ts ↔ KeyValueSites ts :=
  ⟨key_sites_of_local hs,local_of_key_sites⟩

end L4YAML.Tests.Guards.KeySiteCoordinateReduction
