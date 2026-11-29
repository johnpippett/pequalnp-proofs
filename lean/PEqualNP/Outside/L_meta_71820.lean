import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_71820

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.not, [6]⟩, ⟨GateOp.and, [10, 4]⟩, ⟨GateOp.or, [11, 3]⟩, ⟨GateOp.or, [9, 11]⟩, ⟨GateOp.and, [9, 12]⟩, ⟨GateOp.and, [0, 8]⟩, ⟨GateOp.not, [14]⟩, ⟨GateOp.or, [5, 14]⟩, ⟨GateOp.or, [15, 12]⟩, ⟨GateOp.or, [18, 13]⟩, ⟨GateOp.not, [17]⟩, ⟨GateOp.and, [20, 19]⟩, ⟨GateOp.not, [12]⟩, ⟨GateOp.not, [21]⟩], 23⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20495847 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_71820

theorem PEqualNP.Outside.L_meta_71820 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20495847 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_71820.witness, PEqualNP.Outside.L_meta_71820.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_71820.witness_represents⟩
