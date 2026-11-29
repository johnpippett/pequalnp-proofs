import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70444

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [3, 4]⟩, ⟨GateOp.or, [4, 1]⟩, ⟨GateOp.or, [5, 6]⟩, ⟨GateOp.and, [6, 5]⟩, ⟨GateOp.or, [2, 11]⟩, ⟨GateOp.or, [6, 7]⟩, ⟨GateOp.or, [5, 8]⟩, ⟨GateOp.or, [10, 4]⟩, ⟨GateOp.and, [14, 15]⟩, ⟨GateOp.or, [2, 0]⟩, ⟨GateOp.and, [12, 19]⟩, ⟨GateOp.and, [10, 16]⟩, ⟨GateOp.or, [21, 18]⟩, ⟨GateOp.or, [19, 6]⟩, ⟨GateOp.or, [22, 20]⟩], 24⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16030915 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_70444

theorem PEqualNP.Outside.L_meta_70444 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16030915 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_70444.witness, PEqualNP.Outside.L_meta_70444.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_70444.witness_represents⟩
