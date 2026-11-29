import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_75112

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [5, 4]⟩, ⟨GateOp.or, [10, 6]⟩, ⟨GateOp.not, [11]⟩, ⟨GateOp.or, [9, 0]⟩, ⟨GateOp.or, [1, 13]⟩, ⟨GateOp.and, [12, 14]⟩, ⟨GateOp.not, [15]⟩], 16⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33012835 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_75112

theorem PEqualNP.Outside.L_meta_75112 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 7 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33012835 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_75112.witness, PEqualNP.Outside.L_meta_75112.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_75112.witness_represents⟩
