import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_71686

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [2, 6]⟩, ⟨GateOp.or, [8, 0]⟩, ⟨GateOp.or, [4, 11]⟩, ⟨GateOp.and, [12, 10]⟩, ⟨GateOp.or, [7, 1]⟩, ⟨GateOp.not, [8]⟩, ⟨GateOp.or, [10, 11]⟩, ⟨GateOp.or, [14, 16]⟩, ⟨GateOp.or, [14, 5]⟩, ⟨GateOp.and, [13, 15]⟩, ⟨GateOp.and, [5, 12]⟩, ⟨GateOp.or, [7, 4]⟩, ⟨GateOp.and, [16, 18]⟩, ⟨GateOp.not, [17]⟩, ⟨GateOp.or, [13, 22]⟩, ⟨GateOp.or, [24, 23]⟩], 25⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20493639 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_71686

theorem PEqualNP.Outside.L_meta_71686 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20493639 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_71686.witness, PEqualNP.Outside.L_meta_71686.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_71686.witness_represents⟩
