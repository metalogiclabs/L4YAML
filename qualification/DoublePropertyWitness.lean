import IndicatorCounterexample
import PropertyRouteCarrier
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.TokenParser
open L4YAML.Proofs.StreamAccum L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.IndentStackCover (FrameLevel)
open L4YAML.Tests.Guards.IndicatorCounterexample (next prep okN okN_eq okU okU_eq next_eq pre_of indicator_of_ok content_of_ok)
open L4YAML.Tests.Guards.PropertyRouteCarrier
namespace L4YAML.Tests.Guards.DoublePropertyWitness
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

def sample (reverse : Bool) := if reverse then ": &a !\n-" else ": ! &a\n-"
def a (r : Bool) := scanSeed (sample r)
def b (r : Bool) := next (a r)
def c (r : Bool) := next (b r)
def d (r : Bool) := next (c r)
def e (r : Bool) := next (d r)
def x (r : Bool) := prep (a r)
def y (r : Bool) := prep (b r)
def z (r : Bool) := prep (c r)
def w (r : Bool) := prep (d r)
def k1 (r : Bool) := if r then '&' else '!'
def k2 (r : Bool) := if r then '!' else '&'
lemma ab (r : Bool) : scanNextToken (a r) = .ok (some (b r)) := next_eq (by cases r <;> native_decide)
lemma bc (r : Bool) : scanNextToken (b r) = .ok (some (c r)) := next_eq (by cases r <;> native_decide)
lemma cd (r : Bool) : scanNextToken (c r) = .ok (some (d r)) := next_eq (by cases r <;> native_decide)
lemma de (r : Bool) : scanNextToken (d r) = .ok (some (e r)) := next_eq (by cases r <;> native_decide)
lemma hpA (r : Bool) : scanNextToken_preprocess (a r) = .ok (some (x r,':')) := pre_of (by cases r <;> native_decide)
lemma hpB (r : Bool) : scanNextToken_preprocess (b r) = .ok (some (y r,k1 r)) := pre_of (by cases r <;> native_decide)
lemma hpC (r : Bool) : scanNextToken_preprocess (c r) = .ok (some (z r,k2 r)) := pre_of (by cases r <;> native_decide)
lemma hpD (r : Bool) : scanNextToken_preprocess (d r) = .ok (some (w r,'-')) := pre_of (by cases r <;> native_decide)
lemma hiA (r : Bool) : IndicatorStep (x r) (b r) ':' := ⟨by cases r <;> native_decide,indicator_of_ok (hpA r) (by cases r <;> native_decide) (by cases r <;> native_decide) (ab r)⟩
lemma hiD (r : Bool) : IndicatorStep (w r) (e r) '-' := ⟨by cases r <;> native_decide,indicator_of_ok (hpD r) (by cases r <;> native_decide) (by cases r <;> native_decide) (de r)⟩
lemma hcB (r : Bool) : ContentStep (y r) (c r) (k1 r) :=
  ⟨by cases r <;> native_decide,fun h => ((by cases r <;> native_decide : (adOf (y r)).col ≠ 0) h).elim,
    content_of_ok (hpB r) (by cases r <;> native_decide) (by cases r <;> native_decide) (by cases r <;> native_decide) (bc r)⟩
lemma hcC (r : Bool) : ContentStep (z r) (d r) (k2 r) :=
  ⟨by cases r <;> native_decide,fun h => ((by cases r <;> native_decide : (adOf (z r)).col ≠ 0) h).elim,
    content_of_ok (hpC r) (by cases r <;> native_decide) (by cases r <;> native_decide) (by cases r <;> native_decide) (cd r)⟩
lemma pathA (r : Bool) : ScanPrefix (sample r) (a r) := .seed
lemma pathB (r : Bool) : ScanPrefix (sample r) (b r) := (pathA r).step (ab r)
lemma framesB (r : Bool) : TFrames0 ⟨(sample r).toList,0⟩ (b r) := by
  have hT := scanSeed_frames0 (sample r)
  have hK := scanSeed_colonKey (sample r)
  have h0 : (a r).flowLevel = 0 := by cases r <;> native_decide
  have B : BaseStep (sample r) (a r) (b r) := ⟨ab r,h0,pathA r,(scanSeed_depth0 (sample r)).2,hT,.inr hK⟩
  have bundle := bundle_of_prefix (pathA r)
  exact (keyColon_of_colonKey hT hK h0 bundle.akpi bundle.sound (hpA r) (hiA r) (colonWalk_of_step bundle h0 (hpA r) (hiA r)) (ab r)).resolve_right
    (L4YAML.Tests.Guards.TraceColonRest.block_colon_owed_false B (hpA r) ⟨okN_eq (by cases r <;> native_decide),okN_eq (by cases r <;> native_decide)⟩ (hiA r))

def lastValueB (s : ScannerState) : Bool := match s.tokens.back? with | some t => t.val == .value | none => false
lemma last_value_of {s : ScannerState} (h : lastValueB s = true) : ∃ u, s.tokens.back? = some u ∧ u.val = .value := by
  unfold lastValueB at h
  cases hx : s.tokens.back? with
  | none => rw [hx] at h; cases h
  | some u => rw [hx] at h; exact ⟨u,rfl,by simpa using h⟩
def isPh (t : Positioned YamlToken) : Bool := match t.val with | .placeholder => true | _ => false
def fullB (s : ScannerState) : Bool :=
  match s.tokens.toList.reverse with
  | _ :: rest => (match rest.dropWhile isPh with | t :: _ => t.val.isNodeProperty | [] => false)
  | [] => false
lemma dropWhile_ph {t : Positioned YamlToken} {r : List (Positioned YamlToken)} (ht : isPh t = false) :
    ∀ mid : List (Positioned YamlToken), (∀ m ∈ mid, isPh m = true) → (mid ++ t :: r).dropWhile isPh = t :: r
  | [], _ => by simp [ht]
  | m :: mid, h => by
    simp only [List.cons_append,List.dropWhile,h m (by simp)]
    exact dropWhile_ph ht mid fun x hx => h x (by simp [hx])
lemma full_sound {s : ScannerState} (h : PropFull s) : fullB s = true := by
  obtain ⟨ts,t1,mid,t2,htl,h1,_,hm⟩ := h
  have hr : s.tokens.toList.reverse = t2 :: (mid.reverse ++ t1 :: ts.reverse) := by rw [htl]; simp
  have h1' : isPh t1 = false := by unfold isPh; cases hv : t1.val <;> simp_all [YamlToken.isNodeProperty]
  unfold fullB
  rw [hr]; simp only
  rw [dropWhile_ph h1' mid.reverse (fun m hm' => by unfold isPh; rw [hm m (by simpa using hm')])]
  exact h1
lemma firstPath (r : Bool) : PropertyOutPath (sample r) (c r) := by
  have hl : ∃ u, (b r).tokens.back? = some u ∧ (u.val = .value ∨ u.val = .key) := by
    obtain ⟨u,h,hv⟩ := last_value_of (by cases r <;> native_decide : lastValueB (b r) = true)
    exact ⟨u,h,.inl hv⟩
  exact .first (pathB r) (framesB r) (by cases r <;> native_decide) (by cases r <;> native_decide)
    (by cases r <;> native_decide) hl (hpB r) (bc r) (hcB r) (by cases r <;> decide) (by cases r <;> native_decide)
lemma secondPath (r : Bool) : PropertyOutPath (sample r) (d r) := by
  have other : (k2 r = '!' ∧ AnchorLast (c r)) ∨ (k2 r = '&' ∧ TagLast (c r)) := by
    cases r
    · exact .inr ⟨rfl,tagLast_of_tag (hcB false).2.2⟩
    · exact .inl ⟨rfl,anchorLast_of_anchor (hcB true).2.2⟩
  have notfull : ¬ PropFull (c r) := by
    intro h
    have hfalse : fullB (c r) = false := by cases r <;> native_decide
    have htrue := full_sound h
    rw [hfalse] at htrue
    cases htrue
  exact .more (firstPath r) (by cases r <;> native_decide) (by cases r <;> native_decide) (hpC r) (cd r) (hcC r) other notfull (by cases r <;> native_decide)
lemma framesE (r : Bool) : TFrames0 ⟨(sample r).toList,0⟩ (e r) :=
  propertyOutPath_closes_seqAt (secondPath r) (by cases r <;> native_decide) (de r) (hpD r) (hiD r)
    (by cases r <;> native_decide) ⟨rfl,by cases r <;> native_decide,[],by cases r <;> native_decide⟩
lemma finalStop (r : Bool) : scanNextToken (e r) = .ok none := okN_eq (by cases r <;> native_decide)
lemma finalDP (r : Bool) : (e r).directivesPresent = false := by cases r <;> native_decide
lemma finalDng (r : Bool) : scanLoop_checkDanglingNode (e r) = .ok () := okU_eq (by cases r <;> native_decide)
lemma finalFV (r : Bool) : scanLoop_checkFlowValueIndent (e r) = .ok () := okU_eq (by cases r <;> native_decide)
lemma finalDepth (r : Bool) : (e r).flowLevel = 0 := by cases r <;> native_decide
lemma actual_tokens (r : Bool) : scan (sample r) = .ok ((unwindIndents (e r) (-1)).emit .streamEnd).tokens := by
  change scanLoop (a r) (((sample r).utf8ByteSize+1)*4) = _
  have hf : ((sample r).utf8ByteSize+1)*4 = 36 := by cases r <;> native_decide
  rw [hf]
  simp only [scanLoop,ab,bc,cd,de,finalStop,finalDepth,finalDP,finalDng,finalFV]
  rfl
lemma trace_of_both_orders (r : Bool) (tokens : Array (Positioned YamlToken)) (hs : scan (sample r) = .ok tokens) :
    TraceOf (sample r) (L4YAML.Proofs.Serialization.TokenEvents.tokenEvents tokens) := by
  rw [actual_tokens] at hs
  cases hs
  exact finish_of_frames0 (framesE r) (finalStop r) (finalDP r) (finalDng r) (finalFV r)

#print axioms trace_of_both_orders
#eval [false,true].map fun r => (sample r,(parseYaml (sample r)).toOption.isSome)
end L4YAML.Tests.Guards.DoublePropertyWitness
