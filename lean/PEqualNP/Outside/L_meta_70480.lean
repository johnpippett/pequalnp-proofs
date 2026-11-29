import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70480

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [7, 7]⟩, ⟨GateOp.or, [6, 5]⟩, ⟨GateOp.and, [0, 5]⟩, ⟨GateOp.and, [1, 10]⟩, ⟨GateOp.or, [7, 11]⟩, ⟨GateOp.and, [6, 0]⟩, ⟨GateOp.or, [4, 3]⟩, ⟨GateOp.or, [8, 11]⟩, ⟨GateOp.or, [4, 2]⟩, ⟨GateOp.or, [18, 13]⟩, ⟨GateOp.and, [16, 17]⟩, ⟨GateOp.and, [14, 19]⟩, ⟨GateOp.or, [12, 20]⟩, ⟨GateOp.or, [21, 22]⟩], 23⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16096385 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_70480

theorem PEqualNP.Outside.L_meta_70480 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16096385 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_70480.witness, PEqualNP.Outside.L_meta_70480.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_70480.witness_represents⟩
