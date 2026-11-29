import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_72072

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [2, 5]⟩, ⟨GateOp.or, [4, 9]⟩, ⟨GateOp.or, [6, 1]⟩, ⟨GateOp.and, [3, 7]⟩, ⟨GateOp.or, [12, 10]⟩, ⟨GateOp.not, [10]⟩, ⟨GateOp.and, [8, 15]⟩, ⟨GateOp.or, [10, 5]⟩, ⟨GateOp.or, [0, 14]⟩, ⟨GateOp.and, [11, 18]⟩, ⟨GateOp.not, [10]⟩, ⟨GateOp.or, [16, 19]⟩, ⟨GateOp.or, [21, 13]⟩, ⟨GateOp.not, [22]⟩], 23⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 21609703 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_72072

theorem PEqualNP.Outside.L_meta_72072 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 21609703 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_72072.witness, PEqualNP.Outside.L_meta_72072.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_72072.witness_represents⟩
