/-
Private general-degree Multibrot AL6.3. A genuine one-hole
proper representative and a marked original representative are
related by the previously derived strict increasing onto real
coordinate map. Pull both complete consecutive intervals back
exactly, retaining the actual local path. This has no additional
geometric or width premise.
-/
module
public import GeneralMultibrot.CanonicalActualALOneHoleMarkRep

@[expose] public section
open Set Function
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
noncomputable section
namespace GeneralMultibrot.CanonicalFullContinuum
set_option maxHeartbeats 1700000

structure LocalSidePull {h:ℝ}(α:ProperIdealPath h 0 0 univ univ)
    (M:Set ℝ)(f:ℝ→ℝ)(a b c d:ℝ) where
  a' : ℝ
  b' : ℝ
  c' : ℝ
  d' : ℝ
  ha : f a'=a
  hb : f b'=b
  hc : f c'=c
  hd : f d'=d
  ma : a'∈M
  mb : b'∈M
  mc : c'∈M
  md : d'∈M
  free0 : Disjoint M (Ioo a' b')
  free1 : Disjoint M (Ioo c' d')
  rep : ProperIdealPath h 0 0 (Ioo a' b') (Ioo c' d')
  eqpath : rep.path=α.path

/-- Pull the actual complete local side labels from the original
same physical path's global real intervals. -/
theorem actual_AL_pull_local_side_pair {h:ℝ}(α:ProperIdealPath h 0 0 univ univ)
    {M N:Set ℝ}{f:ℝ→ℝ}(fm:StrictMono f)(fs:Surjective f)(hMarks:∀x:ℝ,x∈M↔f x∈N)
    {a b c d:ℝ}(hA:a∈N∧b∈N∧Disjoint N (Ioo a b))
    (hB:c∈N∧d∈N∧Disjoint N (Ioo c d))
    (hStart:f (α.path 0).re∈Ioo a b)(hFinish:f (α.path 1).re∈Ioo c d):
    Nonempty (LocalSidePull α M f a b c d):=by
  obtain ⟨a',ha⟩:=fs a;obtain ⟨b',hb⟩:=fs b;obtain ⟨c',hc⟩:=fs c;obtain ⟨d',hd⟩:=fs d
  have hM₀:Disjoint M (Ioo a' b'):=by
    rw [disjoint_left]
    intro x hx hI
    have hfx:f x∈Ioo a b:=by rw [←ha,←hb];exact ⟨fm hI.1,fm hI.2⟩
    exact disjoint_left.mp hA.2.2 ((hMarks x).mp hx) hfx
  have hM₁:Disjoint M (Ioo c' d'):=by
    rw [disjoint_left]
    intro x hx hI
    have hfx:f x∈Ioo c d:=by rw [←hc,←hd];exact ⟨fm hI.1,fm hI.2⟩
    exact disjoint_left.mp hB.2.2 ((hMarks x).mp hx) hfx
  have hx:(α.path 0).re∈Ioo a' b':=
    ⟨fm.lt_iff_lt.mp (by rw [ha];exact hStart.1),fm.lt_iff_lt.mp (by rw [hb];exact hStart.2)⟩
  have hy:(α.path 1).re∈Ioo c' d':=
    ⟨fm.lt_iff_lt.mp (by rw [hc];exact hFinish.1),fm.lt_iff_lt.mp (by rw [hd];exact hFinish.2)⟩
  let β:ProperIdealPath h 0 0 (Ioo a' b') (Ioo c' d'):=⟨α.path,α.interior,⟨hx,α.start.2⟩,⟨hy,α.finish.2⟩⟩
  exact ⟨⟨a',b',c',d',ha,hb,hc,hd,(hMarks _).mpr (ha.symm ▸ hA.1),(hMarks _).mpr (hb.symm ▸ hA.2.1),
    (hMarks _).mpr (hc.symm ▸ hB.1),(hMarks _).mpr (hd.symm ▸ hB.2.1),hM₀,hM₁,β,rfl⟩⟩

theorem LocalSidePull.pull_hop {h:ℝ}{α:ProperIdealPath h 0 0 univ univ}{M:Set ℝ}{f:ℝ→ℝ}
    {a b c d:ℝ}(L:LocalSidePull α M f a b c d)(hf:Injective f)
    (h:(a=c∧b=d)∨b=c∨d=a):
    (L.a'=L.c'∧L.b'=L.d')∨L.b'=L.c'∨L.d'=L.a':=by
  rcases h with ⟨h₀,h₁⟩|h|h
  · exact Or.inl ⟨hf (by rw [L.ha,L.hc,h₀]),hf (by rw [L.hb,L.hd,h₁])⟩
  · exact Or.inr (Or.inl (hf (by rw [L.hb,L.hc,h])))
  · exact Or.inr (Or.inr (hf (by rw [L.hd,L.ha,h])))

theorem LocalSidePull.push_hop {h:ℝ}{α:ProperIdealPath h 0 0 univ univ}{M:Set ℝ}{f:ℝ→ℝ}
    {a b c d:ℝ}(L:LocalSidePull α M f a b c d)
    (h:(L.a'=L.c'∧L.b'=L.d')∨L.b'=L.c'∨L.d'=L.a'):
    (a=c∧b=d)∨b=c∨d=a:=by
  rcases h with ⟨h₀,h₁⟩|h|h
  · exact Or.inl ⟨L.ha.symm.trans ((congrArg f h₀).trans L.hc),L.hb.symm.trans ((congrArg f h₁).trans L.hd)⟩
  · exact Or.inr (Or.inl (L.hb.symm.trans ((congrArg f h).trans L.hc)))
  · exact Or.inr (Or.inr (L.hd.symm.trans ((congrArg f h).trans L.ha)))

end GeneralMultibrot.CanonicalFullContinuum
