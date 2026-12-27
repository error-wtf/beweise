# 3 · Virialsatz und Energiefluss

## Dilatation und Gleichgewicht

Für yₐ(x)=y(x/a), a>0, beweist [dilation](V31Scale.lean) auf den tatsächlichen schwachen M1-Feldern W₂(yₐ)=aW₂(y) und W₄(yₐ)=W₄(y)/a. Falls die Gesamtenergie bei a=1 minimal ist, verschwindet die Ableitung von aW₂+W₄/a dort. [virial_field](V31Flux.lean) liefert W₂=W₄. Ist die Summe E⋆, erhält man W₂=W₄=E⋆/2.

## Variationsschritt · analytischer Entwurf

Für ein angenommenes Kapazitätsminimum Z betrachte eine glatte Variation η mit kompaktem Träger in einem Ring außerhalb null. Sie erhält für beide Vorzeichen kleiner Parameter die Positivität und die Randwerte. Die Monotonie muss dabei nicht erhalten bleiben. Das ist nur zulässig, wenn zuvor die Recovery auch für diese gestörten Felder gerechtfertigt ist. Das Ringargument nahe null bleibt unverändert, da die Störung dort verschwindet. Zusammen mit W[Z]=E⋆ würde dies die Minimalität gegenüber diesen Variationen liefern.

Bei positiver Untergrenze für Z auf dem Träger kann man unter dem Integral differenzieren. Für die reduzierte Dichte r²(Z′/Z)²+4ℓ²r²Z′⁴ folgt nach Division durch zwei

    ∫ [F η′ − r² Z′² η/Z³] dr = 0,
    F = r²(Z′/Z² + 8ℓ²Z′³).

Somit ist die schwache Gleichung F′=−r²Z′²/Z³. Ihre rechte Seite ist lokal integrierbar. Auf kompakten Ringen besitzt F daher einen absolut stetigen Vertreter. Die Abbildung v↦r²(v/Z²+8ℓ²v³) hat positive Ableitung und ist bijektiv. Ihre stetige Umkehrung liefert einen stetigen Vertreter von Z′. Anschließend ist F stetig differenzierbar. Der Übergang vom Variationsminimum zur klassischen Gleichung steht in Lean noch aus.

## Formale Folgerungen aus der klassischen Gleichung

Die Produktregel ergibt (ZF)′=8ℓ²r²Z′⁴. Der Fluss ist nichtnegativ und fallend, sein Produkt mit Z ist wachsend. Für die Spur am Ursprung genügt die Endlichkeit des Integrals von FZ′, denn

    FZ′ = r² Z′²/Z² + 8ℓ² r² Z′⁴.

Wäre ZF≥b>0, so gälte auf jedem Intervall [a,1] die untere Schranke b(log Z(1)−log Z(a)) für dieses Integral. Sie divergiert für a→0. Damit geht ZF am Ursprung gegen null. [V31Origin](V31Origin.lean) prüft den Randwert, die Existenz eines Flussgrenzwertes und die Integration der Produktregel. [classical_field](V31Field.lean) führt diese Schritte für ein klassisches Radialfeld zusammen.

    P = lim F = 8ℓ²∫₀^∞ r² Z′⁴ dr.

Bei Virialbalance und Gesamtenergie E⋆ gilt P=GW₄=GE⋆/2. Diese Identifikation ist im Fernfeldsatz explizit vorausgesetzt.
