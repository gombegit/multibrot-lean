/- Exact adjacent pin at prescribed metric heights on the actual
residue tower. Integer relabeling is a literal shift of the
retained child/next-old ordinary strip, not an equality modulo 1. -/
module
public import GeneralMultibrot.ActualB13RetainedCrossOrdinaryShift
public import GeneralMultibrot.ActualB13PrescribedFiniteShiftedPaths
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualPhaseABoundedMetricTower
open GeneralMultibrot.ActualPhaseAB10 GeneralMultibrot.ActualPhaseANestedRefinement
open GeneralMultibrot.CanonicalDeckStrip GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.CanonicalQuadCore (S)
namespace GeneralMultibrot.ActualNormalizedFilledEnd

theorem actual_native_residue_exact_height_pin_for_old_labels
    {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B Hphys m H C Hlink C' Cx θ Cref:ℝ}
    {T:Tower hd c b B}{hc:c∈RepellingInfinite d}
    {V:RetainedB8Tower T hc Hphys m H C}(X:RetainedB8Cross V Hlink C' Cx)
    (Q:∀n i,LocalStrips T n i θ Cref)(F:∀n i,Fin (T.q n)→ℂ→ℂ)
    (hChild:∀n i j,(Q n i).childLift j=((V.W n i).g j).T'∘F n i j)
    (hFm:∀n i j,MapsTo (F n i j) (S θ) (S ((V.W n i).childH j)))
    (hFp:∀n i j,∀z∈S θ,F n i j (z+1)=F n i j z+1)
    (hOld:∀n i j u,(Q (n+1) (T.child n i j)).oldLift u=
      X.cross.G n i j u∘(Q n i).childLift j)
    (n l:ℕ)(v:Fin (T.p (n+l)))
    (j u:∀t:ℕ,Fin (T.q (n+t)))
    (hj:∀t,T.child (n+t) (T.residue n l v t) (j t)=T.residue n l v (t+1))
    (h:ℕ→ℝ)(hh:∀t,h t∈Ioo 0 θ)(k:ℕ→ℤ)(G:ℕ→ℂ→ℂ)
    (hNative:∀t<l,∀z∈S ((V.W (n+t) (T.residue n l v t)).childH (j t)),
      G t (((V.W (n+t) (T.residue n l v t)).g (j t)).T' z)=
        X.cross.G (n+t) (T.residue n l v t) (j t) (u (t+1))
          (((V.W (n+t) (T.residue n l v t)).g (j t)).T' (z+k (t+1)))):
    ∀t<l,
      (Q (n+(t+1)) (T.residue n l v (t+1))).oldLift (u (t+1))
        ((h (t+1):ℂ)*I+k (t+1))=
      G t ((Q (n+t) (T.residue n l v t)).childLift (j t) ((h (t+1):ℂ)*I)):=by
  intro t ht
  let z:ℂ:=(h (t+1):ℂ)*I
  have hz:z∈S θ:=by simpa[z,S] using hh (t+1)
  have hp:=actual_retained_cross_germ_is_ordinary_oldLift_shift X Q F hChild hFm hFp hOld
    (n+t) (T.residue n l v t) (j t) (u (t+1)) (k (t+1)) (hNative t ht) z hz
  rw[hj t] at hp
  exact hp.symm

end GeneralMultibrot.ActualNormalizedFilledEnd
