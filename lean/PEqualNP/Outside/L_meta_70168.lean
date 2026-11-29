import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70168

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [7, 1]⟩, ⟨GateOp.or, [5, 4]⟩, ⟨GateOp.and, [3, 6]⟩, ⟨GateOp.or, [10, 11]⟩, ⟨GateOp.or, [8, 5]⟩, ⟨GateOp.and, [14, 4]⟩, ⟨GateOp.or, [2, 15]⟩, ⟨GateOp.or, [3, 6]⟩, ⟨GateOp.or, [17, 16]⟩, ⟨GateOp.and, [13, 18]⟩, ⟨GateOp.or, [12, 19]⟩], 20⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 11768896 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_70168

theorem PEqualNP.Outside.L_meta_70168 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 11768896 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_70168.witness, PEqualNP.Outside.L_meta_70168.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_70168.witness_represents⟩
