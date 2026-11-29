import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_69966

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [4, 7]⟩, ⟨GateOp.and, [10, 8]⟩, ⟨GateOp.not, [4]⟩, ⟨GateOp.or, [6, 10]⟩, ⟨GateOp.or, [5, 12]⟩, ⟨GateOp.or, [11, 14]⟩, ⟨GateOp.and, [15, 13]⟩], 16⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9640134 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_69966

theorem PEqualNP.Outside.L_meta_69966 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 7 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9640134 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_69966.witness, PEqualNP.Outside.L_meta_69966.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_69966.witness_represents⟩
