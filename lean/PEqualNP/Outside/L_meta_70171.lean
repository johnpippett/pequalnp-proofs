import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70171

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [5, 7]⟩, ⟨GateOp.or, [3, 0]⟩, ⟨GateOp.or, [3, 2]⟩, ⟨GateOp.or, [3, 4]⟩, ⟨GateOp.or, [6, 5]⟩, ⟨GateOp.or, [1, 13]⟩, ⟨GateOp.and, [15, 14]⟩, ⟨GateOp.or, [10, 0]⟩, ⟨GateOp.and, [12, 10]⟩, ⟨GateOp.and, [4, 8]⟩, ⟨GateOp.or, [18, 16]⟩, ⟨GateOp.or, [19, 20]⟩], 21⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 11768928 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_70171

theorem PEqualNP.Outside.L_meta_70171 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 11768928 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_70171.witness, PEqualNP.Outside.L_meta_70171.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_70171.witness_represents⟩
