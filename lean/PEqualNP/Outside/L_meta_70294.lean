import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70294

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [1, 0]⟩, ⟨GateOp.or, [5, 4]⟩, ⟨GateOp.or, [7, 2]⟩, ⟨GateOp.or, [1, 8]⟩, ⟨GateOp.and, [13, 12]⟩, ⟨GateOp.or, [10, 13]⟩, ⟨GateOp.or, [11, 6]⟩, ⟨GateOp.or, [15, 12]⟩, ⟨GateOp.or, [14, 3]⟩, ⟨GateOp.or, [16, 18]⟩, ⟨GateOp.and, [17, 19]⟩], 20⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 12987619 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_70294

theorem PEqualNP.Outside.L_meta_70294 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 12987619 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_70294.witness, PEqualNP.Outside.L_meta_70294.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_70294.witness_represents⟩
