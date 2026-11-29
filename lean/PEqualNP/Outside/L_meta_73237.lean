import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73237

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [0, 9]⟩, ⟨GateOp.not, [3]⟩, ⟨GateOp.or, [10, 7]⟩, ⟨GateOp.and, [8, 4]⟩, ⟨GateOp.or, [6, 11]⟩, ⟨GateOp.and, [1, 10]⟩, ⟨GateOp.or, [8, 4]⟩, ⟨GateOp.or, [11, 9]⟩, ⟨GateOp.not, [1]⟩, ⟨GateOp.not, [16]⟩, ⟨GateOp.and, [12, 19]⟩, ⟨GateOp.or, [13, 20]⟩, ⟨GateOp.and, [17, 21]⟩, ⟨GateOp.not, [22]⟩], 23⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24620392 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_73237

theorem PEqualNP.Outside.L_meta_73237 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24620392 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_73237.witness, PEqualNP.Outside.L_meta_73237.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_73237.witness_represents⟩
