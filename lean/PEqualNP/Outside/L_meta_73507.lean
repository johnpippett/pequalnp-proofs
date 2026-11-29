import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73507

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.not, [9]⟩, ⟨GateOp.or, [2, 3]⟩, ⟨GateOp.or, [9, 0]⟩, ⟨GateOp.and, [1, 10]⟩, ⟨GateOp.not, [8]⟩, ⟨GateOp.or, [6, 11]⟩, ⟨GateOp.or, [15, 8]⟩, ⟨GateOp.and, [4, 14]⟩, ⟨GateOp.or, [3, 11]⟩, ⟨GateOp.or, [13, 17]⟩, ⟨GateOp.and, [16, 12]⟩, ⟨GateOp.or, [20, 19]⟩, ⟨GateOp.or, [21, 5]⟩], 22⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24692203 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_73507

theorem PEqualNP.Outside.L_meta_73507 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24692203 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_73507.witness, PEqualNP.Outside.L_meta_73507.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_73507.witness_represents⟩
