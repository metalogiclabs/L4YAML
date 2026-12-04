# L4YAML tag identities and continuation experiments

The compiler used here is Lean 4.36.0, revision `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`.

`UriDomain.lean` proves an exact fixed-point characterization for the production URI-body emitter. It also proves injectivity on that restricted domain and the concrete collision between the distinct stored strings `a b` and `a%20b`. All three printed axiom profiles are exactly `propext`, `Classical.choice`, and `Quot.sound`. The compiler exit is zero. The warnings concern deprecated tactic names and unused simp arguments.

The characterization concerns URI-body encoding. Parser normalization, directive expansion, standard shorthand expansion and the sentinel representation for local tags are additional operations. A universal stored-node round-trip theorem has not been proved here.

`StoredDomain.lean` executes 20,252 distinct programmatic tag strings in two emitter modes and through both production parsers. All 81,008 comparisons agree with the classification in `predicts`. Exactly 11,542 preserve the original stored tag. The domain is a root plain scalar with content `v`, explicit tags retained and an empty directive table. The expected behavior treats legal URI bodies byte-for-byte, preserves safe standard shorthand under the ordinary writer, and recognizes the existing sentinel representation for locally resolved `!!` tags. The result is a finite experiment.

`ScannerBoundary.lean` compiles four malformed percent-escape controls. Both public direct tag scanners accept each input, and both production parser pipelines reject each with `ScanError.malformedUriEscape`. Valid-escape controls pass. The case of the hex digits is retained. `%41` and `A` remain distinct stored tag strings. YAML 1.2.2 section 5.6 requires exact tag-character comparison without escape expansion.

The combined repair is based on scanner PR #410 at `bde8602e2553cbe893dfa97bce47abf2750f5138` and emitter PR #409 at `09fd174a24e7feb238b76c32357fc222f08b5be5`. It preserves locally resolved tag identity at both parser producers, expands standard shorthand to its standard URI in verbatim mode, and places a document-end marker before a subsequent directive section. The malformed-source regression is replaced by independent scanner-rejection and programmatic-emitter assertions. Two comment-writer proof statements compile by definitional equality after the stream implementation changes.

The latest full qualification is https://github.com/metalogiclabs/L4YAML/actions/runs/47429847082 . Its harness is `0734c35e1a860cba43f0d5ac0bbbceb61d9cf0a9`. The pre-census source tree is `6667720ae42d3caa436f9fb254406701d2d3c26d`. Qualification is pending at this checkpoint. The harness checks passing assertion totals as well as executable exit statuses.

The preceding run https://github.com/metalogiclabs/L4YAML/actions/runs/47427284556 failed during the complete build. Its retained artifact is `15893446244`, SHA-256 `bb7de16e616239aa7762fd0046ad838733a59ce85ca7e8bc9484fada9220ce81`. It predates the two comment-proof corrections.

R2 remains at three measured critical positions in the retained public overlay. Both additional local whole-module compiler experiments ended with exit 137 and produced no proof result. The hosted continuation experiment is https://github.com/metalogiclabs/L4YAML/actions/runs/47430532050 . It passes the stored column/payment pair already available to the colon path into the actual dash producer. Its harness is `eaaa802293dff9ebdd08a0e1fc0072231b543ea1`, tree `cbd7c77db4fa9747a2692d65275568c19ea10a76`. The normalized projected source tree is `ebb2684b0c58f6e01ae5e20acad3bacc2165282a`. The projected build passed and the strict compiler experiment is in progress. No critical retirement is claimed.

The standalone #384 integration against owner `f33ddd21b2a483e821f31021899b22f0583e0063` passed 65,435/65,435 native checks and the repository gates. Its qualified source is `4d41cb5f587ebd7192d8661e8723c15aa18c486f`, tree `9c9562815539aca89b6838d1fd7bacecf31c4aa4`. Artifact `15891156906` has SHA-256 `9a2924e3f0dfe512a6b4b075fd770049baa31e780286f805c4445368b0141e0f`.

The first standalone #361 job completed successfully while its native log reported 64,784/64,786. Its two P163 assertions require reconciliation with duplicate-TAG rejection. Its artifact `15890019377` has SHA-256 `4805a6c7607acb014a7001b479e5aa88f6de455204f7805edd0d2c3db20c7e53`. That candidate has incomplete qualification.
