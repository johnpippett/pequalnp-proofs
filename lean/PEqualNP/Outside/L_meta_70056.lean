import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70056

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.and, [8, 1]⟩, ⟨GateOp.or, [0, 10]⟩, ⟨GateOp.or, [9, 11]⟩, ⟨GateOp.not, [12]⟩, ⟨GateOp.and, [4, 5]⟩, ⟨GateOp.or, [8, 1]⟩, ⟨GateOp.or, [14, 15]⟩, ⟨GateOp.and, [13, 16]⟩], 17⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9707744 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_70056

theorem PEqualNP.Outside.L_meta_70056 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 8 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9707744 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_70056.witness, PEqualNP.Outside.L_meta_70056.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_70056.witness_represents⟩
