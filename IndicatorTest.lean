import Tests.Guards.Proofs.TraceSidesCensus
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.TokenParser
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.IndentStackCover (FrameLevel)
namespace IndicatorTest
def input := ": !\n-"
def out (r : Except ScanError (Option ScannerState)) : ScannerState :=
  match r with | .ok (some t) => t | _ => default
def hits (r : Except ScanError (Option ScannerState)) : Bool :=
  match r with | .ok (some _) => true | _ => false
lemma hit {r : Except ScanError (Option ScannerState)} (h : hits r = true) :
    r = .ok (some (out r)) := by
  match r with
  | .ok (some t) => rfl
  | .ok none | .error _ => contradiction
def a := scanSeed input
def b := out (scanNextToken a)
def s := out (scanNextToken b)
def prep (r : Except ScanError (Option (ScannerState × Char))) :=
  match r with | .ok (some (x,_)) => x | _ => default
def dash (r : Except ScanError (Option (ScannerState × Char))) :=
  match r with | .ok (some (_,c)) => c == '-' | _ => false
lemma landing {r : Except ScanError (Option (ScannerState × Char))} (h : dash r = true) :
    r = .ok (some (prep r,'-')) := by
  match r with
  | .ok (some (x,c)) =>
    simp [dash] at h
    subst c
    rfl
  | .ok none | .error _ => contradiction
def p := prep (scanNextToken_preprocess s)
def t := out (scanNextToken_dispatchBlockIndicators (adOf p) '-')
def empty (r : Except ScanError (Option ScannerState)) :=
  match r with | .ok none => true | _ => false
lemma pass {r : Except ScanError (Option ScannerState)} (h : empty r = true) :
    r = .ok none := by
  match r with
  | .ok none => rfl
  | .ok (some _) | .error _ => contradiction
lemma ok {r : Except ScanError Unit} (h : r.isOk = true) : r = .ok () := by
  cases r with
  | ok x => cases x; rfl
  | error => contradiction
lemma incompatible : ¬ TraceSides input := by
  intro sides
  have h1 : scanNextToken a = .ok (some b) := hit (by native_decide)
  have h2 : scanNextToken b = .ok (some s) := hit (by native_decide)
  have hp : scanNextToken_preprocess s = .ok (some (p,'-')) := landing (by native_decide)
  have gate : BlockGate p '-' := ⟨pass (by native_decide), pass (by native_decide)⟩
  have dispatch : scanNextToken_dispatchBlockIndicators (adOf p) '-' = .ok (some t) :=
    hit (by native_decide)
  have h3 : scanNextToken s = .ok (some t) := by
    have hd : scanNextToken_checkDanglingNode s p = .ok () := ok (by native_decide)
    have hf : scanNextToken_checkFlowValueIndent s p = .ok () := ok (by native_decide)
    have hn : scanNextToken_checkNoPendingDirectives p = .ok () := ok (by native_decide)
    have hb : scanNextToken_checkBareDocument p = .ok () := ok (by native_decide)
    have flow := gate.2
    unfold adOf at flow dispatch
    simp only [scanNextToken, hp, hd, hf, gate.1, hn, hb, flow, dispatch,
      bind, Except.bind, pure, Except.pure]
  have za : a.flowLevel = 0 := by native_decide
  have zb : b.flowLevel = 0 := by native_decide
  have zs : s.flowLevel = 0 := by native_decide
  have zt : t.flowLevel = 0 := by native_decide
  have da := (scanSeed_depth0 input).2
  let g := (framesColonGap_of_sides sides).framesKeyGap.framesFlowGap.framesGap.gap
  have eb := (g.block a b h1 za zb ⟨da, g.seed⟩).2
  have db : Depth0 ⟨input.toList,0⟩ b :=
    ⟨eb.1.depth0, da.2.1.step h1 za zb da.2.2, da.2.2.step h1⟩
  have es := (g.block b s h2 zb zs ⟨db, eb⟩).2
  have ds : Depth0 ⟨input.toList,0⟩ s :=
    ⟨es.1.depth0, db.2.1.step h2 zb zs db.2.2, db.2.2.step h2⟩
  have base : BaseStep input s t := ⟨h3,zs,es.2.2.2.1,ds,es.1,es.2.1⟩
  have hi : IndicatorStep p t '-' := ⟨by native_decide,dispatch⟩
  have prop : PropLast s := by
    have h : s.tokens.back?.map (fun w => w.val.isNodeProperty) = some true := by native_decide
    cases e : s.tokens.back? with
    | none => simp [e] at h
    | some w => exact ⟨w,e,by simpa [e] using h⟩
  have hn : ¬ NodeLast s := by
    rintro ⟨v,hv,h⟩
    have neg : s.tokens.back?.map (fun w => decide (w.val.isNodeBody = true ∨
      w.val = .flowSequenceEnd ∨ w.val = .flowMappingEnd)) = some false := by native_decide
    simp [hv] at neg
    rcases h with h|h|h
    · exact Bool.false_ne_true (neg.1.symm.trans h)
    · exact neg.2.1 h
    · exact neg.2.2 h
  have seq : SeqAt s p '-' := ⟨rfl, by native_decide, [], by native_decide⟩
  exact sides.indicatorRest s t p '-' base zt hp gate hi (.inl rfl) hn
    (.inr ⟨by native_decide,.inr (.inr ⟨seq,.inr (.inl prop)⟩)⟩)
#print axioms incompatible
end IndicatorTest
