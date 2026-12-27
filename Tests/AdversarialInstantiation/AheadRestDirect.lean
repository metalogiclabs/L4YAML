module

public import Tests.AdversarialInstantiation.AheadRestWitness
import all Tests.AdversarialInstantiation.AheadRestWitness
import all Tests.AdversarialInstantiation.AheadRestCheck
public meta import Tests.AdversarialInstantiation.AheadRestCheck

/-!
# Direct witnesses for the two item 961 inputs (§7.7, SideAheadRest)

Use the grammar of the first entry and the key of the second entry.
Neither a prefix frame theorem nor a claim about all accepted inputs is needed.
-/

namespace Tests.AdversarialInstantiation.AheadRestDirect
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.Serialization.SerializationWellFormed L4YAML.Proofs.Serialization.TokenEvents
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.IndentStackCover
open Tests.AdversarialInstantiation.P961

/-- With one mapping level at the saved column, the lower stack is forced.
This works for either value of the property flag. -/
lemma singleton_iff {s : ScannerState} {a : SurfPos} {pr : Bool}
    {l : FrameLevel} (h : levelsOf s = [l]) :
    TKeyStay0 pr a s ↔ l = FrameLevel.map s.simpleKey.pos.col ∧ TKeyFramesOn pr [] a s := by
  constructor
  · rintro ⟨ks, hk, he | he⟩
    · rw [h] at he
      have hks : [] = ks := (List.cons.inj he).2
      subst ks
      exact ⟨(List.cons.inj he).1, hk⟩
    · rw [h] at he
      cases (List.cons.inj he).2
  · rintro ⟨rfl, hk⟩
    exact ⟨[], hk, .inl h⟩

private lemma free {s e : SurfPos} (h : '-' ∉ s.chars ∧ '.' ∉ s.chars) :
    SForbiddenFree s e := by
  intro pre post he _ _ hf
  rw [he] at h
  cases hf <;> simp at h

private lemma space (r : List Char) (n : Nat) :
    SSeparateInLine ⟨' ' :: r, n⟩ ⟨r, n+1⟩ :=
  .whites _ _ (.mk _ _ _ (.space _ _) (.nil _))

private lemma lf (r : List Char) (n : Nat) :
    SSLComments ⟨'\n' :: r, n⟩ ⟨r, 0⟩ :=
  .withComment _ _ _ (.noSep _ _ (.break _ _ (.lf _ _))) (.nil _)

private lemma anchor (x stop : Char) (r : List Char) (n : Nat)
    (hx : isNsAnchorChar x) (hs : ¬ isNsAnchorChar stop) :
    SCNsAnchorProperty ⟨'&' :: x :: stop :: r, n⟩ ⟨stop :: r, n+2⟩ :=
  .mk _ _ _ (.mk _ _ _ (.mk _ _ _ hx) (.nil _)) (by
    intro t h
    cases h with | mk _ _ _ h => exact hs h)

private lemma tag (x stop : Char) (r : List Char) (n : Nat)
    (hx : isTagCharProp x) (hs : ¬ isTagCharProp stop) (hu : uriEscapesOk [x] = true) :
    SCNsTagProperty ⟨'!' :: x :: stop :: r, n⟩ ⟨stop :: r, n+2⟩ :=
  .primary _ _ _ (.mk _ _ _ (.mk _ _ _ hx) (.nil _)) (by
    intro t h
    cases h with | mk _ _ _ h => exact hs h) ⟨[x], rfl, hu⟩

private def valEvents : List Event := [.defineAnchor "x", .useTag "!"]
private def body : SurfPos := ⟨" b: c".toList, 5⟩
private def stop : SurfPos := ⟨": c".toList, 7⟩

/-- The first value ends before the next key's property run. -/
private lemma entry {r k : List Char} {n : Nat}
    (hp : TCNsProperties 1 .flowOut ⟨r, 3⟩ ⟨'\n' :: k, n⟩ valEvents) :
    TBlockMapEntry 0 ⟨'a' :: ':' :: ' ' :: r, 0⟩ ⟨k, 0⟩ valEvents :=
  .implicitKeyNode 0 _ ⟨':' :: ' ' :: r, 1⟩ ⟨' ' :: r, 2⟩ _ [] valEvents
    (.yamlKey _ _ _ (SNsPlainOneLine.mk _ _ _ _ (.nonIndicator _ 'a' _ 0
      (by change isNsChar 'a'; unfold isNsChar; decide) (by decide)) (.nil _)) (.none _))
    (.mk _ _) (.flowInBlock 1 .blockOut _ ⟨r, 3⟩ ⟨'\n' :: k, n⟩ _ _
      (.inline 1 _ _ (space _ 2)) .of_succ (.propsEmpty _ _ _ _ _ hp) (lf k n))

private lemma rootKey {i : String} (F : Facts i) {k : List Char} {ev : List Event}
    (hl : levelsOf (stateAt i 7) = [FrameLevel.map (stateAt i 7).simpleKey.pos.col])
    (hp : (stateAt i 7).simpleKey.possible = true) (hd : (stateAt i 7).allowDirectives = false)
    (hi : (stateAt i 7).input = i) (hr : i.toList.drop (stateAt i 7).offset = stop.chars)
    (hc : (stateAt i 7).col = stop.col) (hn : (stateAt i 7).peek? ≠ some '#')
    (he : goOut (stateAt i 7).tokens.toList [] = (valEvents ++ ev, []))
    (hf : '-' ∉ i.toList ∧ '.' ∉ i.toList) (hk : '-' ∉ k ∧ '.' ∉ k)
    (hnext : LaterColonOk ⟨k, 0⟩)
    (hfirst : TBlockMapEntry 0 ⟨i.toList, 0⟩ ⟨k, 0⟩ valEvents)
    (hprops : TCNsProperties 0 .blockKey ⟨k, 0⟩ body ev) :
    TKeyStay0 false ⟨i.toList, 0⟩ (stateAt i 7) := by
  have path := prefix_of i 7 (fun j hj => F.ok j (by omega))
  obtain ⟨sp, corr⟩ := corr_of_prefix path
  obtain ⟨pr, hpr, hb⟩ := corr.input_prefix
  rw [hi] at hpr
  have hchars := (drop_of_prefix F.ascii hpr hb).trans hr
  have hcol := corr.col_eq
  have eq : sp = stop := by
    cases sp
    unfold stop
    simp only [SurfPos.mk.injEq]
    exact ⟨hchars, hcol.trans hc⟩
  rw [eq] at corr
  have hbun := bundle_of_prefix path
  refine (singleton_iff hl).mpr ⟨rfl, ?_⟩
  refine ⟨⟨i.toList, 0⟩, stop, ⟨k, 0⟩, stop, 0, [], valEvents, ev,
    ⟨.single _ _ _ _ [] [] (.comments _ _ (.nil _)) (.none _) (.nil _), he⟩,
    corr, ?_, .nil _, fun _ _ h => hn h.2, ?_, fun _ _ => free hk,
    hp, F.kcol7, hd, hbun.base, hbun.mono, nofun⟩
  · intro b hw
    simpa only [List.append_nil] using TImplicitKey.jsonKey ⟨k, 0⟩ stop b (ev ++ []) (.propsContent 0 .blockKey _ body ⟨"b: c".toList, 6⟩ stop ev []
      hprops (space _ 5) nofun (.plain _ _ _ _
        (SNsPlainOneLine.mk _ _ _ _ (.nonIndicator _ 'b' _ 6
          (by change isNsChar 'b'; unfold isNsChar; decide) (by decide)) (.nil _))))
      (L4YAML.Proofs.ScalarProduction.gstar_sswhite_to_gopt_sep hw)
  · intro e w hw
    have bottom : ∀ t v, TBlockMapEntries 0 ⟨i.toList, 0⟩ t v →
        TResumeFrames (TFreeStream ⟨i.toList, 0⟩ ⟨k, 0⟩) [] t ([] ++ v) :=
      fun t v h => .bottom _ _ (fun _ => by
        simpa using TLYamlStream.bareRoute (sp_start := ⟨i.toList, 0⟩)
          (.comments _ _ (.nil _)) t v
          (TBlockNode.blockMap 0 .blockIn 0 _ _ _ _ [] v (.none _)
            (.startOfLine _ _ (.nil _)) h) (free hf))
    exact TResumeFrames.mapNext (TResumeFrames.mapOpen bottom (.zero _) hfirst) (.zero _) hnext hw

private def k1 := "&y !u b: c".toList
private def k2 := "!u &y b: c".toList

private lemma first1 : TBlockMapEntry 0 ⟨in1.toList, 0⟩ ⟨k1, 0⟩ valEvents := by
  apply entry (r := "&x\n  !t\n&y !u b: c".toList) (n := 4)
  exact .anchorFirst _ ⟨"\n  !t\n&y !u b: c".toList, 5⟩ _ [.defineAnchor "x"] [.useTag "!"]
    ⟨anchor 'x' '\n' _ 3 (by unfold isNsAnchorChar isNsChar; decide)
      (by unfold isNsAnchorChar isNsChar; decide), rfl⟩
    (.some _ _ _ (.mk _ ⟨"!t\n&y !u b: c".toList, 2⟩ _ [] [.useTag "!"]
      ⟨.commented 1 _ ⟨"  !t\n&y !u b: c".toList, 0⟩ _ (lf _ 5)
        (.mk 1 _ ⟨" !t\n&y !u b: c".toList, 1⟩ _ (.succ 0 _ 0 _ (.zero _))
          (.some _ _ (space _ 1))), rfl⟩
      ⟨tag 't' '\n' _ 2 (by decide) (by decide) rfl, rfl⟩))

private lemma first2 : TBlockMapEntry 0 ⟨in2.toList, 0⟩ ⟨k2, 0⟩ valEvents := by
  apply entry (r := "&x !t\n!u &y b: c".toList) (n := 8)
  exact .anchorFirst _ ⟨" !t\n!u &y b: c".toList, 5⟩ _ [.defineAnchor "x"] [.useTag "!"]
    ⟨anchor 'x' ' ' _ 3 (by unfold isNsAnchorChar isNsChar; decide)
      (by unfold isNsAnchorChar isNsChar; decide), rfl⟩
    (.some _ _ _ (.mk _ ⟨"!t\n!u &y b: c".toList, 6⟩ _ [] [.useTag "!"]
      ⟨.inline 1 _ _ (space _ 5), rfl⟩
      ⟨tag 't' '\n' _ 6 (by decide) (by decide) rfl, rfl⟩))

private lemma key1 : TCNsProperties 0 .blockKey ⟨k1, 0⟩ body [.defineAnchor "y", .useTag "!"] :=
  .anchorFirst _ ⟨" !u b: c".toList, 2⟩ _ [.defineAnchor "y"] [.useTag "!"]
    ⟨anchor 'y' ' ' _ 0 (by unfold isNsAnchorChar isNsChar; decide)
      (by unfold isNsAnchorChar isNsChar; decide), rfl⟩
    (.some _ _ _ (.mk _ ⟨"!u b: c".toList, 3⟩ _ [] [.useTag "!"]
      ⟨space _ 2, rfl⟩ ⟨tag 'u' ' ' _ 3 (by decide) (by decide) rfl, rfl⟩))

private lemma key2 : TCNsProperties 0 .blockKey ⟨k2, 0⟩ body [.useTag "!", .defineAnchor "y"] :=
  .tagFirst _ ⟨" &y b: c".toList, 2⟩ _ [.useTag "!"] [.defineAnchor "y"]
    ⟨tag 'u' ' ' _ 0 (by decide) (by decide) rfl, rfl⟩
    (.some _ _ _ (.mk _ ⟨"&y b: c".toList, 3⟩ _ [] [.defineAnchor "y"]
      ⟨space _ 2, rfl⟩ ⟨anchor 'y' ' ' _ 3 (by unfold isNsAnchorChar isNsChar; decide)
        (by unfold isNsAnchorChar isNsChar; decide), rfl⟩))

lemma stay1 : TKeyStay0 false ⟨in1.toList, 0⟩ (stateAt in1 7) := by
  obtain ⟨hl, hp, _, hd⟩ := P968.pins7 in1 (by simp)
  refine rootKey facts1 hl hp hd ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ first1 key1
  all_goals first | (unfold LaterColonOk; decide) | native_decide

lemma stay2 : TKeyStay0 false ⟨in2.toList, 0⟩ (stateAt in2 7) := by
  obtain ⟨hl, hp, _, hd⟩ := P968.pins7 in2 (by simp)
  refine rootKey facts2 hl hp hd ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ first2 key2
  all_goals first | (unfold LaterColonOk; decide) | native_decide

lemma ahead1 : PropAheadFree ⟨in1.toList, 0⟩ (stateAt in1 6) := in1_ahead_iff.mpr stay1
lemma ahead2 : PropAheadFree ⟨in2.toList, 0⟩ (stateAt in2 6) := in2_ahead_iff.mpr stay2

/-- The same scanner pins cannot justify the property-only branch after the scalar. -/
example : ¬ TKeyStay0 true ⟨in1.toList, 0⟩ (stateAt in1 7) := notStayTrue7 facts1
example : ¬ TKeyStay0 true ⟨in2.toList, 0⟩ (stateAt in2 7) := notStayTrue7 facts2

#print axioms singleton_iff
#print axioms rootKey
#print axioms stay1
#print axioms stay2
#print axioms ahead1
#print axioms ahead2
end Tests.AdversarialInstantiation.AheadRestDirect
