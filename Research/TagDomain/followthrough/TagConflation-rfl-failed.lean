import L4YAML.Parser.Composition
open L4YAML L4YAML.TokenParser
namespace TagConflation
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def standard : String := "%TAG !e! !!\n---\n!!int  5"
def localDoc : String := "%TAG !e! !!\n---\n!e!int 5"

#guard (parseYamlSingleRaw standard).toOption.isSome
#guard (parseYamlSingleRaw localDoc).toOption.isSome
#guard (parseYamlSingleRaw standard).toOption == (parseYamlSingleRaw localDoc).toOption

theorem collision : parseYamlSingleRaw standard = parseYamlSingleRaw localDoc := by
  rfl

#print axioms collision
end TagConflation
