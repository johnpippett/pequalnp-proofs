import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70077

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [4, 3]⟩, ⟨GateOp.or, [7, 4]⟩, ⟨GateOp.or, [1, 2]⟩, ⟨GateOp.or, [5, 8]⟩, ⟨GateOp.or, [6, 5]⟩, ⟨GateOp.or, [0, 2]⟩, ⟨GateOp.and, [13, 10]⟩, ⟨GateOp.and, [7, 12]⟩, ⟨GateOp.and, [14, 15]⟩, ⟨GateOp.or, [17, 16]⟩, ⟨GateOp.or, [19, 18]⟩], 20⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9739395 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_70077

theorem PEqualNP.Outside.L_meta_70077 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9739395 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_70077.witness, PEqualNP.Outside.L_meta_70077.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_70077.witness_represents⟩
