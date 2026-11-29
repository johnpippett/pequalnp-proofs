import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70278

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [4, 0]⟩, ⟨GateOp.and, [10, 6]⟩, ⟨GateOp.or, [2, 0]⟩, ⟨GateOp.and, [3, 7]⟩, ⟨GateOp.or, [12, 1]⟩, ⟨GateOp.or, [9, 13]⟩, ⟨GateOp.and, [14, 8]⟩, ⟨GateOp.or, [1, 4]⟩, ⟨GateOp.or, [11, 15]⟩, ⟨GateOp.and, [17, 5]⟩, ⟨GateOp.or, [16, 19]⟩, ⟨GateOp.or, [20, 18]⟩, ⟨GateOp.or, [7, 17]⟩, ⟨GateOp.not, [21]⟩], 23⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 12950725 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_70278

theorem PEqualNP.Outside.L_meta_70278 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 12950725 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_70278.witness, PEqualNP.Outside.L_meta_70278.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_70278.witness_represents⟩
