import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70414

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [4, 1]⟩, ⟨GateOp.or, [6, 5]⟩, ⟨GateOp.or, [7, 11]⟩, ⟨GateOp.and, [12, 10]⟩, ⟨GateOp.or, [3, 4]⟩, ⟨GateOp.or, [2, 14]⟩, ⟨GateOp.and, [15, 8]⟩, ⟨GateOp.and, [0, 11]⟩, ⟨GateOp.or, [16, 13]⟩, ⟨GateOp.or, [18, 17]⟩], 19⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 15999203 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_70414

theorem PEqualNP.Outside.L_meta_70414 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 15999203 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_70414.witness, PEqualNP.Outside.L_meta_70414.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_70414.witness_represents⟩
