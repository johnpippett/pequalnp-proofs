import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_74845

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.not, [2]⟩, ⟨GateOp.or, [2, 10]⟩, ⟨GateOp.and, [10, 5]⟩, ⟨GateOp.or, [0, 8]⟩, ⟨GateOp.or, [9, 1]⟩, ⟨GateOp.or, [1, 6]⟩, ⟨GateOp.and, [13, 13]⟩, ⟨GateOp.or, [12, 13]⟩, ⟨GateOp.or, [17, 8]⟩, ⟨GateOp.and, [16, 14]⟩, ⟨GateOp.or, [18, 14]⟩, ⟨GateOp.or, [20, 11]⟩, ⟨GateOp.or, [12, 14]⟩, ⟨GateOp.or, [1, 0]⟩, ⟨GateOp.not, [19]⟩, ⟨GateOp.and, [24, 20]⟩], 25⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 27058927 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_74845

theorem PEqualNP.Outside.L_meta_74845 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 27058927 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_74845.witness, PEqualNP.Outside.L_meta_74845.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_74845.witness_represents⟩
