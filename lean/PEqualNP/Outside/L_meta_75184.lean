import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_75184

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.and, [3, 9]⟩, ⟨GateOp.or, [7, 3]⟩, ⟨GateOp.or, [6, 10]⟩, ⟨GateOp.and, [1, 11]⟩, ⟨GateOp.not, [8]⟩, ⟨GateOp.or, [11, 0]⟩, ⟨GateOp.or, [12, 2]⟩, ⟨GateOp.or, [8, 15]⟩, ⟨GateOp.and, [16, 17]⟩, ⟨GateOp.or, [5, 18]⟩, ⟨GateOp.or, [4, 18]⟩, ⟨GateOp.or, [4, 13]⟩, ⟨GateOp.or, [19, 21]⟩], 22⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33141923 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_75184

theorem PEqualNP.Outside.L_meta_75184 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33141923 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_75184.witness, PEqualNP.Outside.L_meta_75184.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_75184.witness_represents⟩
