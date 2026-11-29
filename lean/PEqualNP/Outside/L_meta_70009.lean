import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70009

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [5, 8]⟩, ⟨GateOp.and, [4, 10]⟩, ⟨GateOp.or, [5, 6]⟩, ⟨GateOp.or, [3, 2]⟩, ⟨GateOp.or, [13, 1]⟩, ⟨GateOp.or, [6, 7]⟩, ⟨GateOp.and, [14, 15]⟩, ⟨GateOp.or, [16, 11]⟩, ⟨GateOp.or, [3, 0]⟩, ⟨GateOp.and, [3, 3]⟩, ⟨GateOp.and, [12, 18]⟩, ⟨GateOp.or, [20, 17]⟩], 21⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9672899 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_70009

theorem PEqualNP.Outside.L_meta_70009 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9672899 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_70009.witness, PEqualNP.Outside.L_meta_70009.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_70009.witness_represents⟩
