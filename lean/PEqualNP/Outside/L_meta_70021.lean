import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70021

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [7, 4]⟩, ⟨GateOp.or, [5, 6]⟩, ⟨GateOp.or, [3, 2]⟩, ⟨GateOp.or, [12, 1]⟩, ⟨GateOp.or, [13, 8]⟩, ⟨GateOp.or, [14, 5]⟩, ⟨GateOp.and, [10, 15]⟩, ⟨GateOp.or, [0, 12]⟩, ⟨GateOp.and, [11, 17]⟩, ⟨GateOp.or, [4, 12]⟩, ⟨GateOp.or, [16, 18]⟩], 20⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9673859 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_70021

theorem PEqualNP.Outside.L_meta_70021 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9673859 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_70021.witness, PEqualNP.Outside.L_meta_70021.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_70021.witness_represents⟩
