# Green-Separation: was das Gegenbeispiel zeigt

Die frühere Behauptung, die beiden skalaren Green-Produktionen seien über der ganzen untersuchten Domäne strikt getrennt, ist für die geprüfte Fassung widerlegt. Das Gegenbeispiel betrifft keine Nullstelle von Xi und widerlegt die Riemannsche Vermutung nicht. Die [historische Herleitung](../evidence/green-separation-20261125/BEFUND.md) präzisiert die Figur, Normalisierung und verwendete Manuskriptversion.

## Welche Größen verglichen werden

Wir nennen die **reelle** normierte Differenz der beiden Auswärtsproduktionen hier `δE = (E_L−E_R)/q₀`. Der **komplexe** Ursprungssprung der Volterra-Zustände ist eine andere Größe. Zustandsübereinstimmung impliziert unter derselben quadratischen Form gleiche skalare Produktion. Die inverse Richtung war der fragliche Schritt. Die Hilfsidentität für den Koordinatenwechsel steht in [GreenOrientation](../eigen/riemann/replay/src/GreenOrientation.lean#L22); der Fall am konkreten Xi-Kern wird dagegen durch analytische Restabschätzungen und Intervallarithmetik belegt, nicht durch dieses Lean-Modul allein.

## Wie der Zeuge nachgewiesen wird

- Bei festem `β = 1/4` werden zwei exakte rationale `η`-Endpunkte `−2563/128` und `−164031/8192` benutzt. `δE` ist am ersten nachweislich positiv und am zweiten nachweislich negativ. Der [Intervall-Lauf](../evidence/green-separation-20261125/replay-20261203/gegenprobe.log#L2) zeigt beide Einschließungen. Die analytische Stetigkeitsbegründung steht im [Originalbericht](../evidence/green-separation-20261125/BEFUND.md#L17). Der Zwischenwertsatz liefert einen exakten Gleichheitspunkt; die numerische Suche nach dem Segment ist keine Anpassung und liefert keinen vorgetäuschten exakten Nullstellenwert.
- Auf dem **gesamten Segment** schließt derselbe Lauf eine Nullstelle von `ξ/2` aus. Eine [zweite Kontrolle](../evidence/green-separation-20261125/replay-20261203/segment.log#L1) benutzt die Halbtransforme und ein erstes Moment als Lipschitz-Schranke. Dadurch wird der komplexe Sprung auf demselben Segment von null getrennt, und beide normierten Gesamtproduktionen sind positiv. Ein ausschließlich am Mittelpunkt berechneter Wert würde dafür nicht genügen.
- Unvollständige Gamma-Funktion und direkte Quadratur sind unterschiedliche Rechenwege, benutzen aber dasselbe FLINT und gemeinsam gebundene Quellgrößen. Eine Wiederholung dieser Programme ist Reproduktion, keine unabhängige Rundungsbibliothek und kein neuer Beweis einer globalen Aussage.

## Belege nachvollziehen

[Originalpaket und dessen Manifest](../evidence/green-separation-20261125/SHA256SUMS) · [Laufquittung vom 03.12.](../evidence/green-separation-20261125/replay-20261203/receipt.json) · [Graphknoten](RH-FORSCHUNGSINDEX.md#green-scalar)

Die Archivkopie enthält die Originalskripte, beide unveränderten Quellblobs vom in der Quittung benannten Commit und die ursprünglichen Logs. Die beiden Skripte wurden in einem schreibgeschützten Paket ohne Netzwerk mit python-flint 0.9.0 wiederholt. Beide vollständigen Ausgaben stimmen bytegenau mit den Original-Logs überein. `tools/check_release.py` prüft diese Bindung; es führt die numerischen Skripte nicht erneut aus.

Für einen erneuten numerischen Lauf mit einer bereits verfügbaren Python-Umgebung mit `python-flint == 0.9.0` aus dem Paketverzeichnis:

```sh
sha256sum --strict -c SHA256SUMS
python3 -B gegenprobe.py
python3 -B segment.py
```

Für einen eigenen Lauf dieselbe Version verwenden, das Quellverzeichnis schreibgeschützt mounten und die Ausgabe außerhalb archivierter Belege speichern. Das abweichende Verhalten einer anderen FLINT-Version wäre kein automatischer mathematischer Gegenbefund und müsste zuerst gegen die konkreten Intervallbedingungen geprüft werden.
