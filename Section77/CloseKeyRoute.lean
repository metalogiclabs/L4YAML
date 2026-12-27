import Tests.Guards.Proofs.TraceColonRest

open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
namespace L4YAML.Tests.Guards.CloseKeyRoute

/-- A key open's actual producer. Retain the exact starting state, successful opening
step and the remaining route obligation; a directive-only residue is impossible. -/
def OpenProducer (input : String) (P : ScannerState → Prop) (p : ScannerState) : Prop :=
  P p ∧ ∃ a b c, ScanPrefix input a ∧ scanNextToken a = .ok (some b) ∧
    a.flowLevel = 0 ∧ 1 ≤ b.flowLevel ∧ scanNextToken_preprocess a = .ok (some (p,c)) ∧
    KeyOpenResidue ⟨input.toList, 0⟩ a p ∧ (PropStepClear input a → PropOpenOwed a p)

/-- The path remembers the producer rather than merely its landing. This holds through
all positive-depth steps, regardless of nesting depth. -/
lemma retain_open_producer {input : String} {P : ScannerState → Prop} {s : ScannerState}
    (h : KeyOpenPathOn P input s) : KeyOpenPathOn (OpenProducer input P) input s := by
  induction h with
  | @opened a b p c path h_ok h0 h1 hp hr hP =>
    have h_no := open_no_residue (dirInv_of_prefix path).2 h_ok h0 h1
    have hr' : KeyOpenResidue ⟨input.toList, 0⟩ a p ∧ (PropStepClear input a → PropOpenOwed a p) :=
      hr.resolve_left (fun h => h_no (.inl h))
    exact .opened path h_ok h0 h1 hp hr ⟨hP, a,b,c,path,h_ok,h0,h1,hp,hr'.1,hr'.2⟩
  | step _ h_ok h1 h1' ih => exact ih.step h_ok h1 h1'

/-- At the close, the owed producer and the three restored fields are available together. -/
lemma close_producer {input : String} {P : ScannerState → Prop} {s t : ScannerState}
    (h : KeyOpenPathOn P input s) (h_ok : scanNextToken s = .ok (some t)) (h0 : t.flowLevel = 0) :
    ∃ p, OpenProducer input P p ∧ t.simpleKey = p.simpleKey ∧
      t.implicitValueLine = p.implicitValueLine ∧ t.indents = p.indents := by
  obtain ⟨_,p,_,_,_,hP,hk,hiv,hi⟩ := (retain_open_producer h).close h_ok h0
  exact ⟨p,hP,hk,hiv,hi⟩

/-- Exact state-local demand of an inherited colon, not a surrogate scan predicate. -/
def InheritedColon (s : ScannerState) : Prop :=
  ∃ p t, scanNextToken_preprocess s = .ok (some (p,':')) ∧ IndicatorStep p t ':' ∧
    p.simpleKey.pos.offset ≠ p.offset ∧ p.simpleKey.possible ≠ false ∧
    ¬ ∃ l, p.explicitKeyLine = some l ∧ l ≠ p.line ∧ p.simpleKey.pos.line = l

/-- Executable observation of the exact demand, including the directive gate. -/
def inheritedColonB (s : ScannerState) : Bool :=
  match scanNextToken_preprocess s with
  | .ok (some (p, ':')) =>
    !p.directivesPresent && p.simpleKey.pos.offset != p.offset && p.simpleKey.possible &&
    (match p.explicitKeyLine with | some l => l == p.line || p.simpleKey.pos.line != l | none => true) &&
    (match scanNextToken_dispatchBlockIndicators (adOf p) ':' with | .ok (some _) => true | _ => false)
  | _ => false

lemma explicit_guard_iff (p : ScannerState) :
    (match p.explicitKeyLine with | some l => l == p.line || p.simpleKey.pos.line != l | none => true) = true ↔
      ¬ ∃ l, p.explicitKeyLine = some l ∧ l ≠ p.line ∧ p.simpleKey.pos.line = l := by
  cases h : p.explicitKeyLine with
  | none => simp
  | some l =>
    simp only [Bool.or_eq_true,beq_iff_eq,bne_iff_ne,Option.some.injEq]
    constructor
    · rintro (h | h) ⟨m, rfl, hm, hk⟩
      · exact hm h
      · exact h hk
    · intro h
      by_cases hl : l = p.line
      · exact .inl hl
      · exact .inr (fun hk => h ⟨l,rfl,hl,hk⟩)

lemma inheritedColonB_iff (s : ScannerState) : inheritedColonB s = true ↔ InheritedColon s := by
  constructor
  · intro h
    unfold inheritedColonB at h
    split at h
    · rename_i p hp
      simp only [Bool.and_eq_true,Bool.not_eq_true',bne_iff_ne] at h
      obtain ⟨⟨⟨⟨hd,hoff⟩,hposs⟩,he⟩,hok⟩ := h
      split at hok
      · rename_i t ht
        exact ⟨p,t,hp,⟨hd,ht⟩,hoff,by simp [hposs],(explicit_guard_iff p).mp he⟩
      · cases hok
    · cases h
  · rintro ⟨p,t,hp,hi,hoff,hposs,he⟩
    have hd := hi.1
    have ht := hi.2
    change scanNextToken_dispatchBlockIndicators (adOf p) ':' = .ok (some t) at ht
    have hpos : p.simpleKey.possible = true := by simpa using hposs
    unfold inheritedColonB
    simp only [hp,hd,ht,hpos,Bool.not_false,Bool.true_and,Bool.and_true,bne_iff_ne,Bool.and_eq_true]
    exact ⟨hoff,(explicit_guard_iff p).mpr he⟩

def KeyCarrier (sp : SurfPos) (s : ScannerState) : Prop :=
  (∃ pr, TKeyFrames0 pr sp s) ∨ (∃ pr, TKeyStay0 pr sp s)

/-- The existing key proposition is exactly a demand for a carrier, and only then. -/
lemma colonKey_iff_demand {sp : SurfPos} {s : ScannerState} :
    ColonKey sp s ↔ (InheritedColon s → KeyCarrier sp s) := by
  constructor
  · rintro h ⟨p,t,hp,hi,hpos,hposs,hex⟩
    rcases h p t hp hi with hF | hS | hf | hn | he
    · exact .inl hF
    · exact .inr hS
    · exact (hpos hf).elim
    · exact (hposs hn).elim
    · exact (hex he).elim
  · intro h p t hp hi
    by_cases hf : p.simpleKey.pos.offset = p.offset
    · exact .inr (.inr (.inl hf))
    by_cases hn : p.simpleKey.possible = false
    · exact .inr (.inr (.inr (.inl hn)))
    by_cases he : ∃ l, p.explicitKeyLine = some l ∧ l ≠ p.line ∧ p.simpleKey.pos.line = l
    · exact .inr (.inr (.inr (.inr he)))
    rcases h ⟨p,t,hp,hi,hf,hn,he⟩ with hF | hS
    · exact .inl hF
    · exact .inr (.inl hS)

lemma propColonKey_iff_demand {sp : SurfPos} {s : ScannerState} :
    PropColonKey sp s ↔ (InheritedColon s → KeyCarrier sp s) :=
  ⟨fun h => colonKey_iff_demand.mp h.colonKey, fun h => .inr (colonKey_iff_demand.mpr h)⟩

lemma propAheadFree_iff_demand {sp : SurfPos} {s : ScannerState} :
    PropAheadFree sp s ↔ ∀ p c t, scanNextToken_preprocess s = .ok (some (p,c)) →
      ContentStep p t c → scanNextToken s = .ok (some t) → t.simpleKeyAllowed = false →
      PropLast s → ¬ PropOwed s p t c → InheritedColon t → KeyCarrier sp t := by
  constructor
  · intro h p c t hp hc hs ha hl ho hd
    exact colonKey_iff_demand.mp (h p c t hp hc hs ha hl ho) hd
  · intro h p c t hp hc hs ha hl ho
    exact colonKey_iff_demand.mpr (h p c t hp hc hs ha hl ho)

/-- The remaining flow-close side has precisely this producer-to-carrier cut. It
retains the original side hypotheses and exposes the actual open's residue. -/
lemma closeKeyRest_of_producer {input : String}
    (h : ∀ s t p, CloseStep input s t →
      KeyOpenPathOn (fun p => ¬ ValueLineOpen p ∧ ¬ SeqLevelOpen p) input s →
      OpenProducer input (fun p => ¬ ValueLineOpen p ∧ ¬ SeqLevelOpen p) p →
      t.simpleKey = p.simpleKey → t.implicitValueLine = p.implicitValueLine → t.indents = p.indents →
      InheritedColon t → KeyCarrier ⟨input.toList, 0⟩ t) : SideCloseKeyRest input := by
  intro s t C path
  obtain ⟨p,hP,hk,hiv,hi⟩ := close_producer path C.1 C.2.2.1
  exact propColonKey_iff_demand.mpr (h s t p C path hP hk hiv hi)

/-- A reachable, depth-zero state can demand an inherited colon only if its saved
key is still possible on its own line, and the next preprocess stays on that line.
This is independent of the content/flow producer. -/
lemma inherited_colon_same_line {input : String} {s : ScannerState}
    (path : ScanPrefix input s) (h0 : s.flowLevel = 0) (hd : InheritedColon s) :
    s.simpleKeyAllowed = false ∧ s.simpleKey.possible = true ∧ s.simpleKey.pos.line = s.line := by
  obtain ⟨p,t,hp,hi,hpos,hposs,hex⟩ := hd
  have hnf : p.inFlow = false := by
    unfold ScannerState.inFlow
    rw [L4YAML.Proofs.StreamAccum.preprocess_preserves_flowLevel _ _ _ hp, h0]; rfl
  have hkept : KeyKept p := by
    intro l hl
    by_cases he : l = p.line
    · exact .inl he
    · exact .inr ⟨hpos, fun h => hex ⟨l,hl,he,h⟩⟩
  have hposs' : p.simpleKey.possible = true := by simpa using hposs
  have hline := colon_key_line hi hnf hposs' hkept
  have hkey : p.simpleKey = s.simpleKey := by
    rcases L4YAML.Proofs.StreamAccum.preprocess_some_savedKey_shape hp with h | h
    · exact (hpos (by rw [h.2]; rfl)).elim
    · exact h
  have ha : s.simpleKeyAllowed = false := by
    cases hf : s.simpleKeyAllowed with
    | false => rfl
    | true =>
      exact (hpos (by rw [(L4YAML.Proofs.EntryBoundaryLayout.preprocess_saved_key_fresh hf hnf hp).2]; rfl)).elim
  have hsposs : s.simpleKey.possible = true := by rw [← hkey]; exact hposs'
  have hbehind := (bundle_of_prefix path).cf.key hsposs
  unfold L4YAML.Proofs.ColFloor.Behind at hbehind
  have hge := preprocess_line_ge hp
  rw [hkey] at hline
  exact ⟨ha,hsposs,by omega⟩

/-- The common demand also requires both same-line scanner gates to be down.
This covers the document-marker and implicit-value cases at any of the three origins. -/
lemma inherited_colon_gates {input : String} {s : ScannerState}
    (path : ScanPrefix input s) (h0 : s.flowLevel = 0) (hd : InheritedColon s) :
    s.implicitValueLine ≠ some s.line ∧ s.markerOnLine = false := by
  have hs := inherited_colon_same_line path h0 hd
  obtain ⟨p,t,hp,hi,hpos,hposs,hex⟩ := hd
  have hnf : p.inFlow = false := by
    unfold ScannerState.inFlow
    rw [L4YAML.Proofs.StreamAccum.preprocess_preserves_flowLevel _ _ _ hp, h0]; rfl
  have hkept : KeyKept p := by
    intro l hl
    by_cases he : l = p.line
    · exact .inl he
    · exact .inr ⟨hpos, fun h => hex ⟨l,hl,he,h⟩⟩
  have hposs' : p.simpleKey.possible = true := by simpa using hposs
  have hline := colon_key_line hi hnf hposs' hkept
  have hkey : p.simpleKey = s.simpleKey := by
    rcases L4YAML.Proofs.StreamAccum.preprocess_some_savedKey_shape hp with h | h
    · exact (hpos (by rw [h.2]; rfl)).elim
    · exact h
  have hpl : p.line = s.line := by rw [hkey,hs.2.2] at hline; exact hline.symm
  have hd' : (p.implicitValueLine == some p.line) = false ∧ p.markerOnLine = false := by
    have h := hi.2
    have hnf' : (adOf p).inFlow = false := by unfold adOf; split <;> exact hnf
    change scanNextToken_dispatchBlockIndicators (adOf p) ':' = .ok (some t) at h
    have he := L4YAML.Proofs.StreamAccum.scanValue_ok_sameLine_false
      (L4YAML.Proofs.StreamAccum.dispatchBlock_colon_scanValue h) hnf'
    unfold adOf at he
    split at he <;> exact he
  rw [L4YAML.Proofs.StreamAccum.preprocess_preserves_implicitValueLine _ _ _ hp,hpl] at hd'
  have hv : s.implicitValueLine ≠ some s.line := by simpa using hd'.1
  refine ⟨hv, ?_⟩
  have hm := hd'.2
  unfold ScannerState.markerOnLine at hm ⊢
  rw [L4YAML.Proofs.StreamAccum.preprocess_preserves_docStartLine _ _ _ hp,hpl] at hm
  exact hm

/-- One proof discharges the multiline, impossible-key and fresh-key cases for
all three key-demand producers. It does not assume parse success. -/
lemma colonKey_of_no_live_same_line {input : String} {s : ScannerState}
    (path : ScanPrefix input s) (h0 : s.flowLevel = 0)
    (hn : ¬ (s.simpleKeyAllowed = false ∧ s.simpleKey.possible = true ∧ s.simpleKey.pos.line = s.line)) :
    ColonKey ⟨input.toList,0⟩ s :=
  colonKey_iff_demand.mpr fun h => (hn (inherited_colon_same_line path h0 h)).elim

/-- In particular, closing an arbitrarily nested collection on a different line to
its restored key cannot demand a key carrier afterwards. -/
lemma close_key_multiline {input : String} {P : ScannerState → Prop} {s t : ScannerState}
    (C : CloseStep input s t) (path : KeyOpenPathOn P input s)
    (h : ∀ p, OpenProducer input P p → t.simpleKey = p.simpleKey →
      t.implicitValueLine = p.implicitValueLine → t.indents = p.indents → p.simpleKey.pos.line ≠ t.line) :
    PropColonKey ⟨input.toList,0⟩ t := by
  obtain ⟨p,hP,hk,hiv,hi⟩ := close_producer path C.1 C.2.2.1
  exact .inr (colonKey_of_no_live_same_line (C.2.2.2.1.step C.1) C.2.2.1
    (fun hn => h p hP hk hiv hi (by rw [← hk]; exact hn.2.2)))

/-- The three remaining key-side producers, projected to the state whose next
colon could matter. These constructors reproduce the original side hypotheses. -/
inductive KeyDemandOrigin (input : String) : ScannerState → Prop where
  | key {s t p c} : BaseStep input s t → t.flowLevel = 0 →
      scanNextToken_preprocess s = .ok (some (p,c)) → ContentStep p t c →
      t.simpleKeyAllowed = false → KeyOwed ⟨input.toList,0⟩ s p t c →
      (PropLast s → PropOwed s p t c) →
      (c = '&' ∨ c = '!' → PropStepClear input s → PropRunOwed s p c) → KeyDemandOrigin input t
  | ahead {s u p c t} : BaseStep input s u → u.flowLevel = 0 → ¬ PropValueStep s u → ¬ PropSeqStep s u →
      (∀ q d, scanNextToken_preprocess s = .ok (some (q,d)) → ContentStep q u d →
        d = '&' ∨ d = '!' → KeyOwed ⟨input.toList,0⟩ s q u d ∧
          (PropStepClear input s → PropRunOwed s q d)) →
      scanNextToken_preprocess u = .ok (some (p,c)) → ContentStep p t c →
      scanNextToken u = .ok (some t) → t.simpleKeyAllowed = false → PropLast u →
      ¬ PropOwed u p t c → KeyDemandOrigin input t
  | close {s t} : CloseStep input s t →
      KeyOpenPathOn (fun p => ¬ ValueLineOpen p ∧ ¬ SeqLevelOpen p) input s → KeyDemandOrigin input t

def RemainingKeyDemand (input : String) : Prop :=
  ∀ t, KeyDemandOrigin input t → InheritedColon t → KeyCarrier ⟨input.toList,0⟩ t

/-- Exact two-way reduction, not an implication which could lose a side. -/
lemma remaining_key_demand_iff (input : String) :
    RemainingKeyDemand input ↔ SideKey input ∧ SideAheadRest input ∧ SideCloseKeyRest input := by
  constructor
  · intro h
    refine ⟨?_,?_,?_⟩
    · intro s t p c B hz hp hc ha hk hpo hr
      exact propColonKey_iff_demand.mpr (h t (.key B hz hp hc ha hk hpo hr))
    · intro s u B hz hv hs hr
      apply propAheadFree_iff_demand.mpr
      intro p c t hp hc ht ha hl ho hd
      exact h t (.ahead B hz hv hs hr hp hc ht ha hl ho) hd
    · intro s t C path
      exact propColonKey_iff_demand.mpr (h t (.close C path))
  · rintro ⟨hk,ha,hc⟩ t origin hd
    cases origin with
    | key B hz hp hs hf ho hpo hr => exact propColonKey_iff_demand.mp (hk _ _ _ _ B hz hp hs hf ho hpo hr) hd
    | ahead B hz hv hs hr hp hcs ht hap hl ho =>
      exact propAheadFree_iff_demand.mp (ha _ _ B hz hv hs hr) _ _ _ hp hcs ht hap hl ho hd
    | close C path => exact propColonKey_iff_demand.mp (hc _ _ C path) hd

lemma KeyDemandOrigin.reached {input : String} {t : ScannerState} (h : KeyDemandOrigin input t) :
    ScanPrefix input t ∧ t.flowLevel = 0 := by
  cases h with
  | key B hz => exact ⟨B.2.2.1.step B.1,hz⟩
  | ahead B hz _ _ _ hp hc ht =>
    have hf := L4YAML.Proofs.ScannerCorrectness.dispatchContent_preserves_flowLevel _ _ _ hc.2.2
    change _ = (adOf _).flowLevel at hf
    rw [adOf_flowLevel,L4YAML.Proofs.StreamAccum.preprocess_preserves_flowLevel _ _ _ hp,hz] at hf
    exact ⟨(B.2.2.1.step B.1).step ht,hf⟩
  | close C => exact ⟨C.2.2.2.1.step C.1,C.2.2.1⟩

/-- The single remaining key-demand obligation needs only live same-line keys
outside the implicit-value and document-marker lines. This is equivalent, not a
new assumption: the common scanner lemma forces these facts at every demand. -/
lemma remaining_key_demand_iff_live (input : String) : RemainingKeyDemand input ↔
    (∀ t, KeyDemandOrigin input t → t.simpleKeyAllowed = false → t.simpleKey.possible = true →
      t.simpleKey.pos.line = t.line → t.implicitValueLine ≠ some t.line → t.markerOnLine = false →
      InheritedColon t → KeyCarrier ⟨input.toList,0⟩ t) := by
  constructor
  · intro h t ho _ _ _ _ _ hd; exact h t ho hd
  · intro h t ho hd
    obtain ⟨path,h0⟩ := ho.reached
    obtain ⟨ha,hp,hl⟩ := inherited_colon_same_line path h0 hd
    obtain ⟨hv,hm⟩ := inherited_colon_gates path h0 hd
    exact h t ho ha hp hl hv hm hd

/-- With the actual universal colon proof, all 25 trace sides are exactly equivalent
 to two frame-producing sides and one common key-demand theorem. No side statement has
 been narrowed and the reverse implication rules out a dropped obligation. -/
lemma remaining_trace_sides_iff (input : String) :
    TraceSides input ↔ SideContentRest input ∧ SideIndicatorRest input ∧ RemainingKeyDemand input := by
  constructor
  · intro h
    exact ⟨h.contentRest,h.indicatorRest,(remaining_key_demand_iff input).mpr ⟨h.key,h.aheadRest,h.closeKeyRest⟩⟩
  · rintro ⟨content,indicator,demand⟩
    obtain ⟨key,ahead,close⟩ := (remaining_key_demand_iff input).mp demand
    exact ⟨sideDirective input,sideContentNode input,content,sideIndicatorNode input,indicator,
      sideColonNodeBreak input,sideColonKeySide input,sideColonExplicit input,sideColonLine input,sideColonNoKey input,
      L4YAML.Tests.Guards.TraceColonRest.sideColonRest_complete input,key,sideKeyStay input,sideAheadValue input,
      sideAheadSeq input,ahead,sideOpenProp input,sideOpenNode input,sideOpenReal input,sideOpenRest input,
      sideCloseLine input,sideCloseKeyValue input,sideCloseKeySeq input,close,sideCloseAhead input⟩

#print axioms remaining_key_demand_iff
#print axioms remaining_trace_sides_iff
#print axioms inherited_colon_same_line
#print axioms inherited_colon_gates
#print axioms remaining_key_demand_iff_live
#print axioms colonKey_of_no_live_same_line
#print axioms close_key_multiline
#print axioms retain_open_producer
#print axioms close_producer
#print axioms inheritedColonB_iff
#print axioms colonKey_iff_demand
#print axioms propColonKey_iff_demand
#print axioms propAheadFree_iff_demand
#print axioms closeKeyRest_of_producer
end L4YAML.Tests.Guards.CloseKeyRoute
