import IndicatorKindClosure
import IndicatorCounterexample
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.TokenParser
open L4YAML.Proofs.StreamAccum
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Tests.Guards.IndicatorCounterexample
open L4YAML.Tests.Guards.CloseKeyRoute L4YAML.Tests.Guards.IndicatorKindClosure
namespace L4YAML.Tests.Guards.CompactIndicatorWitness
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

def word (q : Bool) := if q then "?\n: ?" else "?\n: -"
def ch (q : Bool) := if q then '?' else '-'
def r0 (q : Bool) := scanSeed (word q)
def r1 (q : Bool) := next (r0 q)
def r2 (q : Bool) := next (r1 q)
def r3 (q : Bool) := next (r2 q)
def z0 (q : Bool) := prep (r0 q)
def z1 (q : Bool) := prep (r1 q)
def z2 (q : Bool) := prep (r2 q)

lemma a01 (q : Bool) : scanNextToken (r0 q) = .ok (some (r1 q)) := next_eq (by cases q <;> native_decide)
lemma a12 (q : Bool) : scanNextToken (r1 q) = .ok (some (r2 q)) := next_eq (by cases q <;> native_decide)
lemma a23 (q : Bool) : scanNextToken (r2 q) = .ok (some (r3 q)) := next_eq (by cases q <;> native_decide)
lemma p0q (q : Bool) : scanNextToken_preprocess (r0 q) = .ok (some (z0 q,'?')) := pre_of (by cases q <;> native_decide)
lemma p1q (q : Bool) : scanNextToken_preprocess (r1 q) = .ok (some (z1 q,':')) := pre_of (by cases q <;> native_decide)
lemma p2q (q : Bool) : scanNextToken_preprocess (r2 q) = .ok (some (z2 q,ch q)) := pre_of (by cases q <;> native_decide)
lemma i0q (q : Bool) : IndicatorStep (z0 q) (r1 q) '?' := ⟨by cases q <;> native_decide,indicator_of_ok (p0q q) (by cases q <;> native_decide) (by cases q <;> native_decide) (a01 q)⟩
lemma i1q (q : Bool) : IndicatorStep (z1 q) (r2 q) ':' := ⟨by cases q <;> native_decide,indicator_of_ok (p1q q) (by cases q <;> native_decide) (by cases q <;> native_decide) (a12 q)⟩
lemma i2q (q : Bool) : IndicatorStep (z2 q) (r3 q) (ch q) := ⟨by cases q <;> native_decide,indicator_of_ok (p2q q) (by cases q <;> native_decide) (by cases q <;> native_decide) (a23 q)⟩
lemma g1q (q : Bool) : BlockGate (z1 q) ':' := ⟨okN_eq (by cases q <;> native_decide),okN_eq (by cases q <;> native_decide)⟩
lemma f0q (q : Bool) : (r0 q).flowLevel = 0 := by cases q <;> native_decide
lemma f1q (q : Bool) : (r1 q).flowLevel = 0 := by cases q <;> native_decide
lemma f2q (q : Bool) : (r2 q).flowLevel = 0 := by cases q <;> native_decide
lemma f3q (q : Bool) : (r3 q).flowLevel = 0 := by cases q <;> native_decide
lemma path0q (q : Bool) : ScanPrefix (word q) (r0 q) := .seed
lemma path1q (q : Bool) : ScanPrefix (word q) (r1 q) := (path0q q).step (a01 q)
lemma path2q (q : Bool) : ScanPrefix (word q) (r2 q) := (path1q q).step (a12 q)
lemma frames0q (q : Bool) : TFrames0 ⟨(word q).toList,0⟩ (r0 q) := scanSeed_frames0 _
lemma key0q (q : Bool) : PropColonKey ⟨(word q).toList,0⟩ (r0 q) := .inr (scanSeed_colonKey _)
lemma base0q (q : Bool) : BaseStep (word q) (r0 q) (r1 q) :=
  ⟨a01 q,f0q q,path0q q,(scanSeed_depth0 _).2,frames0q q,key0q q⟩
lemma frames1q (q : Bool) : TFrames0 ⟨(word q).toList,0⟩ (r1 q) :=
  indicator_nonproperty_frames (base0q q) (p0q q) (i0q q) (.inr rfl)
    (not_node_of (by cases q <;> native_decide)) (not_prop_of (by cases q <;> native_decide))
lemma key1q (q : Bool) : PropColonKey ⟨(word q).toList,0⟩ (r1 q) := .inr
  (colonKey_of_allowed (f1q q) (by cases q <;> native_decide))
lemma sd1q (q : Bool) : SDepth0 ⟨(word q).toList,0⟩ (r1 q) := SDepth0.step
  (a01 q) (f0q q) (f1q q) (bundle_of_prefix (path0q q)) (scanSeed_depth0 _).2.2.1
lemma base1q (q : Bool) : BaseStep (word q) (r1 q) (r2 q) :=
  ⟨a12 q,f1q q,path1q q,⟨(frames1q q).depth0,sd1q q,bundle_of_prefix (path1q q)⟩,frames1q q,key1q q⟩
lemma frames2q (q : Bool) : TFrames0 ⟨(word q).toList,0⟩ (r2 q) := by
  have b := bundle_of_prefix (path1q q)
  exact (keyColon_of_colonKey (frames1q q) (key1q q).colonKey (f1q q) b.akpi b.sound (p1q q)
    (i1q q) (colonWalk_of_step b (f1q q) (p1q q) (i1q q)) (a12 q)).resolve_right
    (L4YAML.Tests.Guards.TraceColonRest.block_colon_owed_false (base1q q) (p1q q) (g1q q) (i1q q))
lemma key2q (q : Bool) : PropColonKey ⟨(word q).toList,0⟩ (r2 q) := .inr (colonKey_iff_demand.mpr (fun h => by
  obtain ⟨p,t,hp,_,_,_,_⟩ := h
  rw [p2q q] at hp
  have hc : ch q ≠ ':' := by cases q <;> decide
  exact (hc (congrArg Prod.snd (Option.some.inj (Except.ok.inj hp)))).elim))
lemma sd2q (q : Bool) : SDepth0 ⟨(word q).toList,0⟩ (r2 q) := SDepth0.step
  (a12 q) (f1q q) (f2q q) (bundle_of_prefix (path1q q)) (sd1q q)
lemma base2q (q : Bool) : BaseStep (word q) (r2 q) (r3 q) :=
  ⟨a23 q,f2q q,path2q q,⟨(frames2q q).depth0,sd2q q,bundle_of_prefix (path2q q)⟩,frames2q q,key2q q⟩
lemma frames3q (q : Bool) : TFrames0 ⟨(word q).toList,0⟩ (r3 q) :=
  indicator_nonproperty_frames (base2q q) (p2q q) (i2q q) (by cases q <;> decide)
    (not_node_of (by cases q <;> native_decide)) (not_prop_of (by cases q <;> native_decide))
lemma stopq (q : Bool) : scanNextToken (r3 q) = .ok none := okN_eq (by cases q <;> native_decide)
lemma dpq (q : Bool) : (r3 q).directivesPresent = false := by cases q <;> native_decide
lemma dngq (q : Bool) : scanLoop_checkDanglingNode (r3 q) = .ok () := okU_eq (by cases q <;> native_decide)
lemma fvq (q : Bool) : scanLoop_checkFlowValueIndent (r3 q) = .ok () := okU_eq (by cases q <;> native_decide)
lemma actual_tokens_q (q : Bool) : scan (word q) = .ok ((unwindIndents (r3 q) (-1)).emit .streamEnd).tokens := by
  change scanLoop (r0 q) (((word q).utf8ByteSize+1)*4) = _
  have h : ((word q).utf8ByteSize+1)*4 = 24 := by cases q <;> native_decide
  rw [h]
  simp only [scanLoop,a01,a12,a23,stopq,f3q,dpq,dngq,fvq]
  rfl

/-- Both compact indicator controls from item 830 now have complete actual
TraceOf certificates through the universal non-property producer. -/
lemma trace_both_compact_controls (q : Bool) (tokens : Array (Positioned YamlToken))
    (hs : scan (word q) = .ok tokens) :
    TraceOf (word q) (L4YAML.Proofs.Serialization.TokenEvents.tokenEvents tokens) := by
  rw [actual_tokens_q q] at hs
  cases hs
  exact finish_of_frames0 (frames3q q) (stopq q) (dpq q) (dngq q) (fvq q)

#eval [false,true].map fun q => (word q,(parseYaml (word q)).toOption.isSome)
#print axioms trace_both_compact_controls
end L4YAML.Tests.Guards.CompactIndicatorWitness
