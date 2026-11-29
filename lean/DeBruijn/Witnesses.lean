module

public import DeBruijn.Check

/-! # The five minimum-discrepancy words printed in Section 4.8

A decimal digit denotes one symbol. The two certificates for each concrete word
check all cyclic windows and the range of the prefix sums for every symbol pair.
The lower bound is the occurrence of a constant window of length `n`.
-/

@[expose] public section

namespace DeBruijn.Witnesses

set_option maxRecDepth 8192

/-- Read each decimal digit of a printed witness as one alphabet symbol. -/
def digits (k : ℕ) [NeZero k] (s : String) : List (Fin k) :=
  s.toList.map fun c => Fin.ofNat k (c.toNat - '0'.toNat)

private theorem check {k n : ℕ} [NeZero (k ^ n)] (hk : 2 ≤ k)
    (l : List (Fin k)) (h : l.length = k ^ n)
    (hw : ((List.range (k ^ n)).map fun i =>
      (List.range n).map fun t => l[(i + t) % (k ^ n)]?).Nodup)
    (hr : ∀ a c : Fin k, a ≠ c → rangeOK (wt a c) n 0 0 0 (l ++ l) = true) :
    CyclicWord.IsDeBruijn (cyc l h) n ∧ CyclicWord.disc (cyc l h) = n := by
  have hx := isDeBruijn_cyc l h (by rw [Fintype.card_fin]) hw
  exact ⟨hx, le_antisymm (disc_cyc_le l h n hr) (hx.le_disc (by simpa using hk))⟩

def word33 : List (Fin 3) :=
  digits 3 ("000221211010202100122201112")

theorem word33_spec :
    CyclicWord.IsDeBruijn (cyc word33 (N := 3 ^ 3) rfl) 3 ∧
    CyclicWord.disc (cyc word33 (N := 3 ^ 3) rfl) = 3 :=
  check (n := 3) (by decide) word33 rfl (by decide +kernel) (by decide +kernel)

def word34 : List (Fin 3) :=
  digits 3 ("00001202120102101122100211212200220121020011110222" ++
    "0201100101222211010002022121112")

theorem word34_spec :
    CyclicWord.IsDeBruijn (cyc word34 (N := 3 ^ 4) rfl) 4 ∧
    CyclicWord.disc (cyc word34 (N := 3 ^ 4) rfl) = 4 :=
  check (n := 4) (by decide) word34 rfl (by decide +kernel) (by decide +kernel)

def word43 : List (Fin 4) :=
  digits 4 ("00021213323100113201220333120200311102322301013130" ++
    "22210303211233")

theorem word43_spec :
    CyclicWord.IsDeBruijn (cyc word43 (N := 4 ^ 3) rfl) 3 ∧
    CyclicWord.disc (cyc word43 (N := 4 ^ 3) rfl) = 3 :=
  check (n := 3) (by decide) word43 rfl (by decide +kernel) (by decide +kernel)

def word35 : List (Fin 3) :=
  digits 3 ("00220102011122102212001211200020022111110202220110" ++
    "01001222221102101010001202202210111121002020212010" ++
    "02112122210000112220011011022220210011101221122000" ++
    "00222121210200101121110002122122020001021112020101" ++
    "2120211010220020120112012201210120021021211")

theorem word35_spec :
    CyclicWord.IsDeBruijn (cyc word35 (N := 3 ^ 5) rfl) 5 ∧
    CyclicWord.disc (cyc word35 (N := 3 ^ 5) rfl) = 5 :=
  check (n := 5) (by decide) word35 rfl (by decide +kernel) (by decide +kernel)

def word53 : List (Fin 5) :=
  digits 5 ("20214042133301221041442331000431212324401304032114" ++
    "32300142220343411134020023141242430334201101022344" ++
    "4103024131322400311204433")

theorem word53_spec :
    CyclicWord.IsDeBruijn (cyc word53 (N := 5 ^ 3) rfl) 3 ∧
    CyclicWord.disc (cyc word53 (N := 5 ^ 3) rfl) = 3 :=
  check (n := 3) (by decide) word53 rfl (by decide +kernel) (by decide +kernel)

end DeBruijn.Witnesses
