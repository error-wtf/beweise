# Änderungen am Archiv

## 08.12.2026 – SSZ: Innere Segmentierung, endliche Traversal-Uhr, gemischte Zustände, Trägheit und Symmetrie (research/prime-inversion-traversal)

- Sieben neue SSZ-Forschungsmodule unter `forschung/ssz/traversal-uhr/` mit **62 zusätzlichen Nanoda-geprüften Deklarationen** (Forschungszweig gesamt jetzt **26 Module / 144 Deklarationen**, alle 7 neuen Module in einem zusammenhängenden frischen Lean-4.35.0-rc4-Durchlauf mit `-DwarningAsError=true`, ohne `sorry`, per `leanexport` und `nanoda_bin` mit ausschließlich `propext`, `Classical.choice`, `Quot.sound` geprüft):
  - `SagnacFactorization.lean` (8 Dekl.): Rapiditätsfaktorisierung $T_\pm = T_0 \cosh\eta\,e^{\pm\eta}$, geometrisches/arithmetisches Mittel, Galilei-Akustik-Gegenkontrolle (`galilean_acoustic_counterexample`) sowie Eigenzeit- und Radarumfangsidentitäten.
  - `TwoComponentTransfer.lean` (7 Dekl.): Skalar-No-Go ohne Stetigkeit (`scalar_composition_nogo`), globale Eindeutigkeit von $(S,J)=(\cosh,\sinh)$ für $S'=J, J'=S$ und Spinorstrom-Invariante $S^2 - J^2 = 4\rho_+\rho_-$.
  - `InnerOuterSegmentation.lean` (7 Dekl.): logarithmische Zerlegung, Eichmehrdeutigkeit $(S_{\text{innen}}, S_{\text{außen}}) \mapsto (h S_{\text{innen}}, S_{\text{außen}}/h)$, stationär rotierende ZAMO-Metrikfaktorisierung, Gegenkontrolle gegen Koordinatengeschwindigkeit und 3-Plattform-Beschleunigungstest.
  - `FiniteTraversalClock.lean` (15 Dekl.): exakte Walk-Ableitungen $\beta_g$, $D_{\mathrm{SR}} = \sin\theta/\sin\varepsilon$, $D_{\text{gap}} = D_{\mathrm{SR}}\cos q$, nicht-asymptotische Schranken, geschlossene Festgeschwindigkeitsformel, Legendre-Einhüllenden-Satz und exakte Bloch-Vektor-Trinität ($\langle\sigma_z\rangle = \beta_g$, $D_{\text{Strom}} = D_{\mathrm{SR}}$, $\langle\sigma_x\rangle = D_{\text{gap}}$, $\langle\sigma_y\rangle = D_{\mathrm{SR}}\sin q$).
  - `MixedStateClock.lean` (6 Dekl.): allgemeine $2\times 2$-Bloch-Dichtematrix, Positivität $\iff |\vec{r}|^2 \le 1$, Reinheit $\operatorname{Tr}(\rho^2) = (1+|\vec{r}|^2)/2$, exakte Uhrenlücke $D_{\text{Strom}}^2 - D_\perp^2 = 2(1-\operatorname{Tr}\rho^2) \ge 0$, Reinheitsäquivalenz und maximal gemischtes Gegenbeispiel $\rho = I/2$.
  - `SegmentationInertia.lean` (9 Dekl.): bedingte Eindeutigkeit $S(v) = \gamma(v)$ aus $dE = v\,dp$ auf $(-c,c)$, 3D-Kraftgesetz $F_\parallel = mS^3 a_\parallel$, $F_\perp = mSa_\perp$, stationäre Rotation ($\vec{v}\cdot\vec{a}=0 \Rightarrow S'=0$), exakte Walk-Massenschale $\mathcal{E}^2 - c^2\mathcal{P}^2 = \mathcal{M}^2 c^4$ und kanonische Massenschalenverletzung bei $q = \pi/2$.
  - `ComovingPhaseAndSymmetry.lean` (10 Dekl.): Äquivalenz $|\beta|<\cos\theta \iff |u\tan\theta|<1 \iff \gamma\sin\theta<1$, glatte Fortsetzung $\varepsilon(\theta,q_*)=\arcsin(\gamma\sin\theta)$ über $\theta=0$, exakte FTC-Integration $\mathcal{L}(\theta,\beta) = (1/\gamma)\int_0^\theta \sqrt{1-u^2\tan^2 s}\,ds$, nicht-asymptotischer Drei-Uhren-Vergleich mit 4.-Ordnung-Integralkoeffizienten sowie unitäre Konjugation $U_{\text{sym}} = S_{\text{half}}^\dagger U_{\text{phys}} S_{\text{half}}$ mit Bloch-Rotation auf $(D_{\mathrm{SR}},0)$ bei unverändertem Massenerwartungswert $\langle M_{\text{sym}}\rangle = D_{\text{gap}}$.
- Technische Gesamtdokumentation `forschung/ssz/traversal-uhr/INNERE_SEGMENTIERUNG.md` ergänzt und Querverweise in `README.md`, `docs/SSZ.md`, `docs/LESEWEGE.md`, `docs/ARBEITSSTAND.md`, `docs/METHODIK.md`, `docs/REPRODUZIEREN.md`, `docs/QUELLEN.md`, `forschung/PRUEFSTAND.md`, `forschung/REGISTER.md` und `SHA256SUMS` aktualisiert. Grenzen unverändert explizit: keine Herleitung der Gitterweite $a$, der Metrikfunktionen $(A,B,\varpi)$, der Zustandsreinheit oder der Arbeits-Energie-Bilanz aus SSZ-Postulaten.

## 04.12.2026 – Forschungszweig Primzahlinversion und Traversal (research/prime-inversion-traversal)

- Neunzehn Forschungsmodule mit 82 kernel-geprüften Deklarationen (Nanoda-Replay, nur propext, Classical.choice, Quot.sound): exakte Transport-, Rechteck- und Stützenidentitäten, ggT-Zerlegung samt endlicher Summenbijektion, Koeffizientenstruktur von μ∗μ, Paritäts- und Vaughan-Identität, Diagonal/Rest-Faktorisierung, Fourier-Walk, Traversal-Uhr, Erst- und Zweite-Ordnungs-Kegelgesetze. Prüfstand, Kontrollprotokoll und die Nanoda-Quittung liegen unter `forschung/`. Die vollständige Faltungs- und Producerfrage (RH) und die Herkunft der Ξ-Wirkung (SSZ) bleiben offen; kein Vollbeweis beansprucht.
- Quellenkontrolle gegen die archivierten Definitionen mit dokumentierten Korrekturen: Region der früheren Boxwerte, kubikfreier Träger von μ∗μ (n = 4 trägt +1), Mellin-Konvention und Koeffizient K̂(ρ−1)/ζ′(ρ)², Schrittreihenfolge des Referenz-Walks (S∘C) mit korrigiertem Vorzeichen der Korrektur zweiter Ordnung, Energie-Impuls-Tensor-T₀₀ mit ω²f². Historische Läufe bleiben in `forschung/belege/kontrollen.txt` und sind als überholt markiert.
- Maschinell erzeugtes Modulregister `forschung/REGISTER.md` aus Quittung und Replay-Liste (`tools/build_research_register.py --check` im Release-Tor) mit Gegenprobentests (`tests/test_research_register.py`): geänderte Quellbytes, Replay-/Quittungs-Drift, veraltete Zählung im Prüfstand und veraltete Registerseite werden abgewiesen.
- Manifestgenerator `tools/build_manifest.py` mit den Ausschlussregeln des Prüfers und Read-back; README verlinkt das Register.

## Öffentliche Forschungsübersicht

- README stellt sechs eigene Beiträge von Carmen Casu und Lino Casu vor. Die neue Beitragsseite verbindet eigene Aussagen mit Satzsignaturen, Axiomen, Replays oder den Intervallprotokollen und zeigt ihre Grenzen. Fremde Arbeit bleibt getrennt.
- Der Archivcheck verlangt die Übereinstimmung der Beitragsseite mit den ausgewählten Quellen und Belegen. Dazu gehören die Bindung an die exakte Quellfassung und der Nachweis der angegebenen Axiomabfrage.

## 03.12.2026 – SSZ-verwandte Beweise und Archivnachtrag

- SSZ-verwandte Mathematik, fachliche Gegenproben sowie Prüf- und Abschlusslogik nach dokumentiertem Bezug erschlossen. Dieselben Bytes werden verknüpft; historische Varianten bleiben getrennt.
- Vier Quellreplays und 15 transitive Axiomabfragen belegt. Der erste Rindler-Readback hatte einen Parserfehler bei einem mehrzeiligen Axiomblock; korrigiert an den unveränderten Logs, ohne Quell- oder Buildänderung.
- Zuvor ausgesparten großen SSZ-TAR und eine zusätzliche Ebene in den TAR-Eltern geprüft. Keine neue Lean-Bytefassung innerhalb dieser TAR-Nachprüfung.

## 03.12.2026 – SSZ-Quellen und Beweise

- SSZ-Systematik mit Leseführung, Einzelnachweisen und Hashregister für aktuelle und historische Lean-Fassungen ergänzt. Keine Vermengung mit RH und keine Änderung der SSZ-Originaldateien.
- Historische D/N-/Rang-Ausgaben und den neuen, separat quittierten Portal-V2-Lauf hinzugefügt. Nicht erneut gerechnete Fassungen, offene Aussagen und Kontrollen sind getrennt ausgewiesen.

## 03.12.2026 – Dokumentation, Belegzuordnung und Archivcheck

- Prüfstatus je Dateifassung mit direkten Links zu Quittungen, Rohlogs und vorhandenen Theorem-Typen. Derselbe Dateiname genügt nicht zur Zuordnung; übereinstimmende Bytes übertragen nicht automatisch den Build-Kontext.
- Leseführung für RH/Volterra, Mellin/arithmetische Produzenten, Green-Gegenbeispiele, SSZ/Mathverify und externe RH/GRH-Arbeit. Der lesbare Forschungsindex gibt den eingefrorenen RH-Graphen wieder; er entscheidet nicht über offene Aussagen.
- Historisches Green-Paket samt Belegskripten ergänzt. Die Wiederholung der beiden Skripte ergibt bytegleiche Rohlogs. Zwölf weitere historische Kontrollprotokolle mit Herkunft und Beleggrenzen dokumentiert; dadurch sind sämtliche Quellen-/Belegangaben des RH-Graphen aufgelöst. Kein neuer RH-Beweis, keine neue physikalische Modellbehauptung.
- Gemeinsamer schreibfreier Archivcheck. Ein Wegfall der verpflichtenden RH-Quittung oder einer Modulzeile kann nicht mehr als grüne Teilmenge durchgehen. Kontrollen mit manipulierten Quittungen bleiben auf temporäre Kopien beschränkt.

## 03.12.2026 – Status und Mathverify-Spiegel

- Archiv und eigene Forschung als „Under construction“ gekennzeichnet. Vollständigkeit des Mathverify-Quellspiegels bedeutet keinen Abschluss der Beweise.
- Aktuellen Mathverify-Projektbaum mit Einstiegsdateien, ursprünglichen Pins, älterer ZIP-Fassung und getrennten Build-/Axiomstatus aufgenommen. Fehlerhafte Fassungen blieben unverändert.

## 03.12.2026 – Erster Archivstand

- Eigenes Material nach Forschungssträngen geordnet, Historieregister, SHA-Manifest und Reproduktionsquittungen aufgenommen.
- Lizenzierte Alpöge-/Sernau-Überarbeitungen unverändert mit Upstream-Lizenzhinweisen übernommen. Das unlizenzierte Erstarchiv bleibt eine mit SHA-256 gebundene externe Quelle.
