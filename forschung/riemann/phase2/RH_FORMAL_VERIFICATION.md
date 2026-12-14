# Formale Verifikation (Phase II)

- **Lean-Toolchain:** `leanprover/lean4:v4.35.0-rc4`
- **Compiler-Flags:** `-DwarningAsError=true`
- **Unabhängiger Kernel:** `nanoda_bin` über `leanexport` (`forschung/replay.py`)
- **Zulässige Axiome:** ausschließlich `propext`, `Classical.choice`, `Quot.sound` (kein `sorry`, kein `sorryAx`).
- **Neue Phase-I/II-RH-Module im aktuellen Bestand:**
  - `ModularPhaseMod9.lean` (`89` Replay-Theoreme, `17` `#print axioms`-Sätze, `STRENG_NANODA`)
  - `LandauMellinBridge.lean` (`23` Replay-Theoreme, `5` `#print axioms`-Sätze, `STRENG_NANODA`)
  - `TorusMoebiusMellin.lean` (`33` Replay-Theoreme, `5` `#print axioms`-Sätze, `STRENG_NANODA`)
  - `XiFourierReduction.lean` (`15` Replay-Theoreme, `9` `#print axioms`-Sätze, `STRENG_NANODA`)
  - `DirectedCorrelationAndTorus.lean` (`63` Replay-Theoreme, `16` `#print axioms`-Sätze, `STRENG_NANODA`, nur `[propext, Classical.choice, Quot.sound]`).
  - `NearFrequencyAndEulerGap.lean` (`29` Replay-Theoreme, `6` `#print axioms`-Sätze, `STRENG_NANODA`, nur `[propext, Classical.choice, Quot.sound]`).
