import TracePrefix
import L4YAML.Parser.Composition
open L4YAML L4YAML.Surface L4YAML.CharPredicates L4YAML.Scanner
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.SerializationWellFormed
open L4YAML.Proofs.Serialization.TokenEvents
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace TracePrefixFixture
abbrev eof : SurfPos := ⟨[],0⟩
abbrev aliasEnd : SurfPos := ⟨['\n'],4⟩
abbrev aliasAt : SurfPos := ⟨'*'::'a'::aliasEnd.chars,2⟩
abbrev secondValue : SurfPos := ⟨' '::aliasAt.chars,1⟩
abbrev secondColon : SurfPos := ⟨':'::secondValue.chars,0⟩
abbrev hEnd : SurfPos := ⟨'\n'::secondColon.chars,6⟩
abbrev hAt : SurfPos := ⟨'h'::hEnd.chars,5⟩
abbrev tagEnd : SurfPos := ⟨' '::hAt.chars,4⟩
abbrev tagAt : SurfPos := ⟨'!'::'t'::tagEnd.chars,2⟩
abbrev secondKey : SurfPos := ⟨' '::tagAt.chars,1⟩
abbrev secondQ : SurfPos := ⟨'?'::secondKey.chars,0⟩
abbrev wEnd : SurfPos := ⟨'\n'::secondQ.chars,3⟩
abbrev wAt : SurfPos := ⟨'w'::wEnd.chars,2⟩
abbrev firstValue : SurfPos := ⟨' '::wAt.chars,1⟩
abbrev firstColon : SurfPos := ⟨':'::firstValue.chars,0⟩
abbrev gEnd : SurfPos := ⟨'\n'::firstColon.chars,6⟩
abbrev gAt : SurfPos := ⟨'g'::gEnd.chars,5⟩
abbrev anchorEnd : SurfPos := ⟨' '::gAt.chars,4⟩
abbrev anchorAt : SurfPos := ⟨'&'::'a'::anchorEnd.chars,2⟩
abbrev firstKey : SurfPos := ⟨' '::anchorAt.chars,1⟩
abbrev start : SurfPos := ⟨'?'::firstKey.chars,0⟩
abbrev input : String := String.ofList start.chars
abbrev expected : List Event := [.defineAnchor "a",.useTag "!",.useAlias "a"]

lemma separated (n : Nat) (cs : List Char) (col : Nat) :
    SSeparate n .flowOut ⟨' '::cs,col⟩ ⟨cs,col+1⟩ :=
  .inline _ _ _ (.whites _ _ (.mk _ _ _ (.space _ _) (.nil _)))
lemma comments (cs : List Char) (col : Nat) : SSLComments ⟨'\n'::cs,col⟩ ⟨cs,0⟩ :=
  .withComment _ _ _ (.noSep _ _ (.break _ _ (.lf _ _))) (.nil _)
lemma plainAt (n : Nat) (ch : Char) (cs : List Char) (col : Nat)
    (safe : isNsPlainSafe .flowOut ch) (nonIndicator : ¬isIndicatorProp ch) :
    TFlowContent n .flowOut ⟨ch::cs,col⟩ ⟨cs,col+1⟩ [] :=
  .plain _ _ _ _ (.mk _ _ _ _ _ (.mk _ _ _ _
    (.nonIndicator _ _ _ _ safe nonIndicator) (.nil _)) (.nil _))

lemma anchorSyntax : SCNsAnchorProperty anchorAt anchorEnd := by
  refine .mk _ _ _ (.mk _ _ _ (.mk 'a' _ _ (by unfold isNsAnchorChar isNsChar; decide)) (.nil _)) ?_
  intro e h
  cases h with | mk _ _ _ hp => exact (by unfold isNsAnchorChar isNsChar; decide : ¬isNsAnchorChar ' ') hp
lemma anchorLeaf : TCNsAnchorProperty anchorAt anchorEnd [.defineAnchor "a"] :=
  ⟨anchorSyntax,by decide⟩
lemma tagSyntax : SCNsTagProperty tagAt tagEnd := by
  refine .primary _ _ _ (.mk _ _ _ (.mk 't' _ _ (by decide)) (.nil _)) ?_ ?_
  · intro e h
    cases h with | mk _ _ _ hp => exact (by decide : ¬isTagCharProp ' ') hp
  · exact ⟨['t'],rfl,by decide⟩
lemma tagLeaf : TCNsTagProperty tagAt tagEnd [.useTag "!"] := ⟨tagSyntax,by decide⟩
lemma aliasSyntax : SCNsAliasNode aliasAt aliasEnd := by
  refine .mk _ _ _ (.mk _ _ _ (.mk 'a' _ _ (by unfold isNsAnchorChar isNsChar; decide)) (.nil _)) ?_
  intro e h
  cases h with | mk _ _ _ hp => exact (by unfold isNsAnchorChar isNsChar; decide : ¬isNsAnchorChar '\n') hp
lemma aliasLeaf : TCNsAliasNode aliasAt aliasEnd [.useAlias "a"] := ⟨aliasSyntax,by decide⟩

lemma keyA : TBlockIndented 0 .blockOut firstKey firstColon [.defineAnchor "a"] := by
  refine .node _ _ _ _ _ (.flowInBlock 1 .blockOut firstKey anchorAt gEnd firstColon _
    (separated 1 _ _) ?_ (comments _ _))
  exact .propsContent _ _ _ _ _ _ _ _
    (.anchorFirst _ _ _ _ _ anchorLeaf (.none _)) (separated 1 _ _)
    (plainAt 1 'g' _ _ (by unfold isNsPlainSafe isNsChar; decide) (by decide))
lemma valueW : TBlockIndented 0 .blockOut firstValue secondQ [] :=
  .node _ _ _ _ _ (.flowInBlock _ _ _ _ _ _ _ (separated 1 _ _)
    (.content _ _ _ _ _ (plainAt 1 'w' _ _ (by unfold isNsPlainSafe isNsChar; decide) (by decide))) (comments _ _))
lemma keyH : TBlockIndented 0 .blockOut secondKey secondColon [.useTag "!"] := by
  refine .node _ _ _ _ _ (.flowInBlock 1 .blockOut secondKey tagAt hEnd secondColon _
    (separated 1 _ _) ?_ (comments _ _))
  exact .propsContent _ _ _ _ _ _ _ _
    (.tagFirst _ _ _ _ _ tagLeaf (.none _)) (separated 1 _ _)
    (plainAt 1 'h' _ _ (by unfold isNsPlainSafe isNsChar; decide) (by decide))
lemma valueAlias : TBlockIndented 0 .blockOut secondValue eof [.useAlias "a"] :=
  .node _ _ _ _ _ (.flowInBlock _ _ _ _ _ _ _ (separated 1 _ _)
    (.alias _ _ _ _ _ aliasLeaf) (comments _ _))
lemma previous : TBlockMapEntry 0 start secondQ [.defineAnchor "a"] := by
  simpa using TBlockMapEntry.explicit _ _ _ _ _ _ _ _ _ (.mk _ _) keyA (.zero _) (.mk _ _) valueW
lemma current : TBlockMapEntry 0 secondQ eof [.useTag "!",.useAlias "a"] :=
  .explicit _ _ _ _ _ _ _ _ _ (.mk _ _) keyH (.zero _) (.mk _ _) valueAlias
lemma history : TMapPrefix 0 start secondQ [.defineAnchor "a"] := by
  simpa using TMapPrefix.push (TStar.nil start) previous (.zero _)
lemma body : TCompactMap 0 start eof expected := by
  simpa using history.complete current (TCompactMapTail.nil _ _)
lemma root : TBlockNode 0 .blockIn start eof expected :=
  compactMap_to_blockNode (by decide)
    (L4YAML.Proofs.StreamAccum.sslComments_refl_of_col0 rfl) (.zero _) body
lemma originalMap (ending : SurfPos) (events : List Event) (map : TCompactMap 0 start ending events) :
    TLYamlStream start ending events := by
  have node : TBlockNode 0 .blockIn start ending events := compactMap_to_blockNode (by decide)
    (L4YAML.Proofs.StreamAccum.sslComments_refl_of_col0 rfl) (.zero _) map
  simpa using TLYamlStream.single start start ending ending events [] (.nil _)
    (TOpt.some _ _ _ (TLAnyDocument.bare _ _ _ (TLBareDocument.mk _ _ _ node))) (TStar.nil _)
lemma stream : TLYamlStream start eof expected := originalMap _ _ body

lemma accepted : (scan input).isOk = true := by native_decide
lemma parsed : (L4YAML.TokenParser.parseYaml input).isOk = true := by native_decide
lemma scannerEvents : (scan input).toOption.map tokenEvents = some expected := by native_decide
lemma trace (tokens : Array (Positioned YamlToken)) (h : scan input = .ok tokens) :
    TraceOf input (tokenEvents tokens) := by
  have eq : tokenEvents tokens = expected := by
    have actual := scannerEvents
    rw [h] at actual
    change some (tokenEvents tokens) = some expected at actual
    exact Option.some.inj actual
  rw [eq]
  exact ⟨0,by simpa [input,eof] using stream⟩

#print axioms stream
#print axioms trace
end TracePrefixFixture
