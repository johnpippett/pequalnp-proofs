import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70234

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [1, 6]⟩, ⟨GateOp.or, [7, 4]⟩, ⟨GateOp.or, [2, 10]⟩, ⟨GateOp.or, [3, 4]⟩, ⟨GateOp.and, [10, 2]⟩, ⟨GateOp.and, [13, 8]⟩, ⟨GateOp.or, [13, 12]⟩, ⟨GateOp.or, [12, 0]⟩, ⟨GateOp.and, [5, 16]⟩, ⟨GateOp.or, [15, 14]⟩, ⟨GateOp.and, [11, 17]⟩, ⟨GateOp.or, [19, 20]⟩, ⟨GateOp.or, [18, 21]⟩], 22⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 11836580 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_70234

theorem PEqualNP.Outside.L_meta_70234 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 11836580 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_70234.witness, PEqualNP.Outside.L_meta_70234.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_70234.witness_represents⟩
