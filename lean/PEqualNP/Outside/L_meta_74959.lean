import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_74959

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [3, 0]⟩, ⟨GateOp.or, [1, 4]⟩, ⟨GateOp.or, [6, 0]⟩, ⟨GateOp.or, [1, 0]⟩, ⟨GateOp.and, [9, 0]⟩, ⟨GateOp.or, [12, 2]⟩, ⟨GateOp.or, [2, 7]⟩, ⟨GateOp.and, [9, 13]⟩, ⟨GateOp.or, [4, 8]⟩, ⟨GateOp.and, [16, 10]⟩, ⟨GateOp.and, [18, 15]⟩, ⟨GateOp.or, [19, 20]⟩, ⟨GateOp.not, [2]⟩, ⟨GateOp.not, [0]⟩, ⟨GateOp.or, [21, 17]⟩, ⟨GateOp.not, [24]⟩], 25⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 31317475 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_74959

theorem PEqualNP.Outside.L_meta_74959 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 31317475 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_74959.witness, PEqualNP.Outside.L_meta_74959.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_74959.witness_represents⟩
