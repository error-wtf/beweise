# E067_LEAN_B_Reduction.lean

- Quelle: [eigen/ssz/ergaenzungen/operatoren/c1ad6a4538ae/E067_LEAN_B_Reduction.lean](../../eigen/ssz/ergaenzungen/operatoren/c1ad6a4538ae/E067_LEAN_B_Reduction.lean)
- Herkunft im Arbeitsbestand: `beweise/Master-V1.L18crv8C/Batch-Audit.WF1RzPym/graph-jsxfibod/E067_LEAN_B_Reduction.lean`; Zuordnung: SSZ-Ergänzung: operatoren.
- SHA-256: `c1ad6a4538ae603d4cc74f1316ab3319c18433d098522ec719808ed418003022`; Arbeitsstand (mtime, UTC): `nicht belegt`.
- Git-Metadaten für die exakten Bytes: kein identischer Git-Blob mit Datierung in der geprüften Pfadhistorie belegt.
- Autoren und Lizenz: [Rollen und Grenzen](../../AUTHORS.md), [Lizenz nach Bereich](../LIZENZEN.md); keine Einzelurheberschaft aus Dateidatum abgeleitet.
- Importzeilen: `Mathlib`
- Namespace-Zeilen: `E067LeanB`

## Prüfstatus dieser Fassung

Die Zuordnung gilt für bytegleichen Quelltext im unten genannten Laufkontext, nicht automatisch für einen abweichenden Importgraphen.

| Lauf | Status | Geprüfte Quellstelle | Beleg |
|---|---|---|---|
| Strichter Replay 10.12. | `STRICT_FULL`; 4 Theorem-Einträge | [`c1ad6a4538ae.E067_LEAN_B_Reduction`](../../eigen/ssz/ergaenzungen/operatoren/c1ad6a4538ae/E067_LEAN_B_Reduction.lean) | [Quittung](../../forschung/belege/quittung.json) · [Rohlog](../../forschung/belege/replay-20261210/logs/SSZ-Operatoren__c1ad6a4538ae_E067_LEAN_B_Reduction.compile.log) · [Theorem-Typen](../../forschung/belege/replay-20261210/typen/SSZ-Operatoren__c1ad6a4538ae_E067_LEAN_B_Reduction.json) |

## Fachliche Einordnung

Historisches algebraisches Vanishing-/Luminal-Lemma mit expliziten Voraussetzungen. Für die verwendete Instanz sind diese Hypothesen separat aus der Quelle zu binden; der Satz setzt sie nicht selbst durch.

## Einzelaussagen

### `P22_vanishes` · theorem

[Original, Zeile 52](../../eigen/ssz/ergaenzungen/operatoren/c1ad6a4538ae/E067_LEAN_B_Reduction.lean#L52). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem P22_vanishes (a3 a4 f ell : ℝ)
    (ha3 : a3 ≠ 0) (hf : f ≠ 0) (hEll : ell ≠ 0) (ha4 : a4 ≠ 0) :
    P22 a3 a4 f ell = 0
```

Im Beweisskript sichtbar: `field_simp` (beseitigt Nenner unter den erforderlichen Nichtnullbedingungen); `ring` (normalisiert Polynomidentitäten); `norm_num` (wertet exakte Zahlenarithmetik und Vergleiche aus); `exact` (übergibt einen expliziten Beweisterm); `rw` (schreibt mit angegebenen Gleichheiten um).

### `luminal_instance` · theorem

[Original, Zeile 71](../../eigen/ssz/ergaenzungen/operatoren/c1ad6a4538ae/E067_LEAN_B_Reduction.lean#L71). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem luminal_instance (K : Matrix (Fin 3) (Fin 3) ℝ) (fh : ℝ)
    (hK : Matrix.det K ≠ 0) :
    K⁻¹ * (fh • K) = fh • (1 : Matrix (Fin 3) (Fin 3) ℝ)
```

Im Beweisskript sichtbar: `calc` (verkettet Gleichheiten oder Ungleichungen); `rw` (schreibt mit angegebenen Gleichheiten um).

## Methodengrenze

Quelltextindex, kein Lean-Parser: Bindungen aus dem Modulkontext, Makros, generierte und mehrzeilig ungewöhnlich formatierte Deklarationen können vom Index abweichen. Die Originaldatei bleibt maßgeblich; die Taktikliste ist kein formaler Abhängigkeitsbeweis.
