import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_74728

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [8, 4]⟩, ⟨GateOp.not, [10]⟩, ⟨GateOp.or, [8, 9]⟩, ⟨GateOp.not, [9]⟩, ⟨GateOp.and, [2, 13]⟩, ⟨GateOp.or, [5, 14]⟩, ⟨GateOp.or, [9, 14]⟩, ⟨GateOp.or, [3, 6]⟩, ⟨GateOp.not, [16]⟩, ⟨GateOp.and, [11, 17]⟩, ⟨GateOp.and, [12, 4]⟩, ⟨GateOp.or, [20, 15]⟩, ⟨GateOp.or, [21, 19]⟩], 22⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 26983523 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_74728

theorem PEqualNP.Outside.L_meta_74728 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 26983523 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_74728.witness, PEqualNP.Outside.L_meta_74728.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_74728.witness_represents⟩
