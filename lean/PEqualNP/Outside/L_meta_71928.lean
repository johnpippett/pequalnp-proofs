import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_71928

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [6, 2]⟩, ⟨GateOp.and, [0, 7]⟩, ⟨GateOp.or, [5, 8]⟩, ⟨GateOp.or, [9, 1]⟩, ⟨GateOp.or, [3, 4]⟩, ⟨GateOp.or, [11, 10]⟩, ⟨GateOp.and, [13, 12]⟩, ⟨GateOp.or, [14, 16]⟩, ⟨GateOp.or, [5, 13]⟩, ⟨GateOp.not, [13]⟩, ⟨GateOp.and, [18, 17]⟩, ⟨GateOp.and, [19, 15]⟩, ⟨GateOp.and, [10, 10]⟩, ⟨GateOp.or, [20, 21]⟩], 23⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20561190 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_71928

theorem PEqualNP.Outside.L_meta_71928 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20561190 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_71928.witness, PEqualNP.Outside.L_meta_71928.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_71928.witness_represents⟩
