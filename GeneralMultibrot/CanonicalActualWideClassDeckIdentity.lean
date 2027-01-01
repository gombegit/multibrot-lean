/-
Private general-degree Multibrot AL6.2. The equality of two
actual common-cover marked ideal intervals determines their
physical end and the exact integer difference of their actual
real lifts. Equality of BOTH ideal intervals of two oriented
marked classes forces the actual transition square to differ
by precisely those two deck indices. This is the geometrical
identity necessary to remove only truly duplicate class
representatives (including reversed orientations).
-/
module
public import GeneralMultibrot.CanonicalActualIntrinsicWideRealization
public import GeneralMultibrot.CanonicalCoherentSideMarkers

@[expose] public section
open Set Filter Topology Complex Function
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalIdeal
noncomputable section
namespace GeneralMultibrot.CanonicalActualWideClassDeckIdentity
set_option maxHeartbeats 2000000

/-- FULL actual lifted side identity, retaining the source
physical end, both real interval endpoints and the actual
unique deck-translation relation between cover maps.
-/
theorem actual_lifted_side_overlap_exact_deck {ι:Type*}{Y:Set ℂ}{N:ι→Filter ℂ}
    {P:ι→ℂ→ℂ}{h:ι→ℝ}{H:Sys Y N P h}{S₀:MarkedSidePartition ι}{base:ι}
    (A B:LiftedHPSide H S₀ base)(hAB:(A.ideal∩B.ideal).Nonempty):
    A.e=B.e∧∃n:ℤ,A.lo+n=B.lo∧A.hi+n=B.hi∧
      ∀z∈S (h A.e),A.T z=B.T (z+n):=by
  obtain ⟨u,⟨x,hx,hxu⟩,⟨y,hy,hyu⟩⟩:=hAB
  let m₁:HPOrdinaryPoint H base u:=⟨A.e,A.T,A.T',A.L,x,
    by rw [←hxu];exact (hpEndOrdinaryPoint H A.L x).nz,
    by rw [←hxu];exact (hpEndOrdinaryPoint H A.L x).lim⟩
  let m₂:HPOrdinaryPoint H base u:=⟨B.e,B.T,B.T',B.L,y,
    by rw [←hyu];exact (hpEndOrdinaryPoint H B.L y).nz,
    by rw [←hyu];exact (hpEndOrdinaryPoint H B.L y).lim⟩
  obtain ⟨he,n,hn,hTrans⟩:=actual_shared_HP_ordinary_point H m₁ m₂
  have he':A.e=B.e:=by simpa [m₁,m₂] using he
  have hn':y=x+n:=by simpa [m₁,m₂] using hn
  have hT:∀z∈S (h A.e),A.T z=B.T (z+n):=by simpa [m₁,m₂] using hTrans
  refine ⟨he',n,?_,?_,hT⟩
  all_goals
    rcases A with ⟨e,s,k,T,T',L⟩
    rcases B with ⟨e',t,j,U,U',R⟩
    change e=e' at he'
    subst e'
    have hx':x∈Ioo (S₀.lo e s+k) (S₀.hi e s+k):=hx
    have hy':y∈Ioo (S₀.lo e t+j) (S₀.hi e t+j):=hy
    have hxy:((Ioo (S₀.lo e s+(k+n:ℤ)) (S₀.hi e s+(k+n:ℤ)))∩
      (Ioo (S₀.lo e t+j) (S₀.hi e t+j))).Nonempty:=by
      refine ⟨y,⟨?_,hy'⟩⟩
      rw [hn']
      push_cast
      exact ⟨by linarith [hx'.1],by linarith [hx'.2]⟩
    obtain ⟨hl,hu⟩:=S₀.overlap e s t (k+n) j hxy
    push_cast at hl hu
    first
    | exact (show S₀.lo e s+k+n=S₀.lo e t+j by linarith)
    | exact (show S₀.hi e s+k+n=S₀.hi e t+j by linarith)

/-- The equality of two wide oriented lifted pairs determines
the actual two deck offsets of their original Arc transition.
This is independent of the common base chart chosen to realize
them. It retains the full ordinary side intervals, not just
picked midpoint equality.
-/
theorem actual_two_lifted_pairs_same_transition {ι:Type*}{Y:Set ℂ}{N:ι→Filter ℂ}
    {P:ι→ℂ→ℂ}{h:ι→ℝ}{H:Sys Y N P h}{S₀:MarkedSidePartition ι}{base:ι}
    (a b:Arc P h)(A A' B B':LiftedHPSide H S₀ base)
    (ha:A.e=a.e)(ha':A'.e=a.f)(hb:B.e=b.e)(hb':B'.e=b.f)
    (hSa:∀z∈S (h a.e),A'.T (a.T z)=A.T z)
    (hSb:∀z∈S (h b.e),B'.T (b.T z)=B.T z)
    (hFirst:(A.ideal∩B.ideal).Nonempty)(hSecond:(A'.ideal∩B'.ideal).Nonempty):
    a.e=b.e∧a.f=b.f∧∃n m:ℤ,A.lo+n=B.lo∧A.hi+n=B.hi∧
      A'.lo+m=B'.lo∧A'.hi+m=B'.hi∧
      ∀z∈S (h a.e),b.T (z+n)=a.T z+m:=by
  obtain ⟨e,n,hL,hU,hT⟩:=actual_lifted_side_overlap_exact_deck A B hFirst
  obtain ⟨f,m,hL',hU',hT'⟩:=actual_lifted_side_overlap_exact_deck A' B' hSecond
  have he:a.e=b.e:=ha.symm.trans (e.trans hb)
  have hf:a.f=b.f:=ha'.symm.trans (f.trans hb')
  refine ⟨he,hf,n,m,hL,hU,hL',hU',?_⟩
  intro z hz
  have hzb:z+n∈S (h b.e):=by rw [←he];exact CanonicalIdeal.add_mem hz n
  have hza':a.T z∈S (h A'.e):=by rw [ha'];exact a.L.m hz
  have hzb':a.T z+m∈S (h B'.e):=by rw [hb',←hf];exact CanonicalIdeal.add_mem (a.L.m hz) m
  have hEq:B'.T (b.T (z+n))=B'.T (a.T z+m):=by
    rw [hSb _ hzb,←hT _ (by rw [ha];exact hz),←hSa _ hz,hT' _ hza']
  have hbb:b.T (z+n)∈S (h B'.e):=by rw [hb'];exact b.L.m hzb
  have h:=congrArg B'.T' hEq
  rwa [B'.L.l _ hbb,B'.L.l _ hzb'] at h

end GeneralMultibrot.CanonicalActualWideClassDeckIdentity
