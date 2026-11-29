import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70026

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [0, 4]⟩, ⟨GateOp.and, [7, 10]⟩, ⟨GateOp.or, [8, 4]⟩, ⟨GateOp.not, [4]⟩, ⟨GateOp.or, [6, 13]⟩, ⟨GateOp.and, [1, 5]⟩, ⟨GateOp.and, [14, 12]⟩, ⟨GateOp.or, [15, 16]⟩, ⟨GateOp.or, [9, 17]⟩, ⟨GateOp.or, [5, 0]⟩, ⟨GateOp.or, [18, 11]⟩, ⟨GateOp.not, [20]⟩], 21⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9673923 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_70026

theorem PEqualNP.Outside.L_meta_70026 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9673923 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_70026.witness, PEqualNP.Outside.L_meta_70026.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_70026.witness_represents⟩
