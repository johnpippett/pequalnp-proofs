import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_75346

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [0, 9]⟩, ⟨GateOp.or, [6, 3]⟩, ⟨GateOp.not, [10]⟩, ⟨GateOp.or, [4, 11]⟩, ⟨GateOp.and, [8, 1]⟩, ⟨GateOp.and, [13, 13]⟩, ⟨GateOp.or, [10, 1]⟩, ⟨GateOp.or, [12, 5]⟩, ⟨GateOp.or, [15, 17]⟩], 18⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33537507 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_75346

theorem PEqualNP.Outside.L_meta_75346 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33537507 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_75346.witness, PEqualNP.Outside.L_meta_75346.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_75346.witness_represents⟩
