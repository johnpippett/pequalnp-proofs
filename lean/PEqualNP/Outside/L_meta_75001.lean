import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_75001

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.not, [9]⟩, ⟨GateOp.or, [3, 2]⟩, ⟨GateOp.or, [8, 9]⟩, ⟨GateOp.or, [4, 5]⟩, ⟨GateOp.not, [12]⟩, ⟨GateOp.and, [14, 11]⟩, ⟨GateOp.or, [15, 13]⟩], 16⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 32742433 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_75001

theorem PEqualNP.Outside.L_meta_75001 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 7 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 32742433 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_75001.witness, PEqualNP.Outside.L_meta_75001.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_75001.witness_represents⟩
