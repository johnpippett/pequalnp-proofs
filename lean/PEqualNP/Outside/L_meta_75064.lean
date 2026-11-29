import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_75064

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [7, 6]⟩, ⟨GateOp.or, [0, 1]⟩, ⟨GateOp.and, [3, 7]⟩, ⟨GateOp.not, [4]⟩, ⟨GateOp.or, [11, 10]⟩, ⟨GateOp.or, [8, 2]⟩, ⟨GateOp.and, [9, 13]⟩, ⟨GateOp.or, [15, 12]⟩, ⟨GateOp.and, [14, 17]⟩, ⟨GateOp.or, [16, 18]⟩, ⟨GateOp.not, [19]⟩], 20⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 32875751 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_75064

theorem PEqualNP.Outside.L_meta_75064 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 32875751 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_75064.witness, PEqualNP.Outside.L_meta_75064.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_75064.witness_represents⟩
