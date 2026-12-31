import L4YAML.Config.Limits
import L4YAML.Output.JsonIx
open L4YAML L4YAML.Scanner.Indexed L4YAML.TokenParser L4YAML.Json

lemma flow_no_reset {s : String} (st : ScannerStateIx s) (h : st.inFlow = true) :
    st.skipToContentS.simpleKeyAllowed = st.simpleKeyAllowed ∧
    st.skipToContentSWithComments.simpleKeyAllowed = st.simpleKeyAllowed := by
  constructor
  · unfold ScannerStateIx.skipToContentS
    dsimp only
    split <;> simp [h]
  · unfold ScannerStateIx.skipToContentSWithComments
    dsimp only
    split <;> simp [h]

def result {ε α : Type} : Except ε α → Option α
  | .ok a => some a
  | .error _ => none

lemma directed : (["{&a\nK: }", "{!a\nK: }", "{!!str\nK: }", "{!\nK: }", "{a: {!\nK: }}",
  "[{},{!\nK: }]", "{! K: }", "{!\nK}", "{!\n}", "[!\nK]"].all fun s =>
    (parseYamlSafe s).isOk && result (parseYaml s) == result (parseYamlSafe s)) = true := by native_decide

lemma nested : result (streamToJson "[&a [&a []], *a]") = some "[[[]],[]]" ∧
    result (streamToJsonIx "[&a [&a []], *a]") = some "[[[]],[]]" := by native_decide

#print axioms flow_no_reset
#print axioms directed
#print axioms nested
