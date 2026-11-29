import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73669

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.and, [3, 7]⟩, ⟨GateOp.or, [4, 5]⟩, ⟨GateOp.or, [9, 10]⟩, ⟨GateOp.not, [4]⟩, ⟨GateOp.or, [13, 8]⟩, ⟨GateOp.or, [12, 0]⟩, ⟨GateOp.and, [13, 9]⟩, ⟨GateOp.and, [14, 11]⟩, ⟨GateOp.and, [6, 2]⟩, ⟨GateOp.and, [9, 14]⟩, ⟨GateOp.and, [0, 19]⟩, ⟨GateOp.or, [17, 15]⟩, ⟨GateOp.or, [21, 18]⟩, ⟨GateOp.or, [12, 16]⟩, ⟨GateOp.not, [20]⟩, ⟨GateOp.not, [0]⟩, ⟨GateOp.and, [22, 24]⟩], 26⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 25873967 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_73669

theorem PEqualNP.Outside.L_meta_73669 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 25873967 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_73669.witness, PEqualNP.Outside.L_meta_73669.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_73669.witness_represents⟩
