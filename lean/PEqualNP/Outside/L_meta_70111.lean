import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70111

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [5, 4]⟩, ⟨GateOp.or, [10, 7]⟩, ⟨GateOp.or, [3, 6]⟩, ⟨GateOp.or, [8, 2]⟩, ⟨GateOp.or, [10, 1]⟩, ⟨GateOp.or, [0, 5]⟩, ⟨GateOp.or, [12, 0]⟩, ⟨GateOp.and, [16, 14]⟩, ⟨GateOp.or, [12, 11]⟩, ⟨GateOp.and, [13, 18]⟩, ⟨GateOp.or, [19, 17]⟩], 20⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 10787905 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_70111

theorem PEqualNP.Outside.L_meta_70111 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 10787905 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_70111.witness, PEqualNP.Outside.L_meta_70111.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_70111.witness_represents⟩
