import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70074

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.not, [0]⟩, ⟨GateOp.or, [3, 7]⟩, ⟨GateOp.and, [10, 5]⟩, ⟨GateOp.or, [7, 11]⟩, ⟨GateOp.or, [13, 4]⟩, ⟨GateOp.or, [8, 2]⟩, ⟨GateOp.and, [15, 14]⟩, ⟨GateOp.not, [14]⟩, ⟨GateOp.and, [6, 17]⟩, ⟨GateOp.or, [18, 16]⟩, ⟨GateOp.or, [19, 12]⟩], 20⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9739362 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_70074

theorem PEqualNP.Outside.L_meta_70074 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9739362 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_70074.witness, PEqualNP.Outside.L_meta_70074.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_70074.witness_represents⟩
