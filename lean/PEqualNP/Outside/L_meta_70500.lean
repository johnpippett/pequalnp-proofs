import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70500

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [0, 7]⟩, ⟨GateOp.or, [3, 8]⟩, ⟨GateOp.or, [1, 10]⟩, ⟨GateOp.and, [9, 9]⟩, ⟨GateOp.not, [8]⟩, ⟨GateOp.not, [9]⟩, ⟨GateOp.or, [6, 10]⟩, ⟨GateOp.and, [9, 13]⟩, ⟨GateOp.or, [2, 5]⟩, ⟨GateOp.and, [18, 16]⟩, ⟨GateOp.and, [11, 12]⟩, ⟨GateOp.or, [19, 20]⟩, ⟨GateOp.or, [9, 21]⟩, ⟨GateOp.not, [7]⟩, ⟨GateOp.and, [17, 15]⟩, ⟨GateOp.not, [22]⟩], 25⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16098534 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_70500

theorem PEqualNP.Outside.L_meta_70500 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16098534 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_70500.witness, PEqualNP.Outside.L_meta_70500.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_70500.witness_represents⟩
