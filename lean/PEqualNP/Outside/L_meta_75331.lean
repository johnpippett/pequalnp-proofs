import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_75331

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.and, [5, 9]⟩, ⟨GateOp.or, [6, 3]⟩, ⟨GateOp.or, [4, 5]⟩, ⟨GateOp.or, [12, 5]⟩, ⟨GateOp.or, [2, 1]⟩, ⟨GateOp.and, [7, 14]⟩, ⟨GateOp.or, [11, 15]⟩, ⟨GateOp.or, [13, 16]⟩], 17⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33529059 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_75331

theorem PEqualNP.Outside.L_meta_75331 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 8 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33529059 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_75331.witness, PEqualNP.Outside.L_meta_75331.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_75331.witness_represents⟩
