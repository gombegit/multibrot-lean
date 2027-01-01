/- Nested actual outer contours: an upper height lies inside the lower
   contour; the raised map stays strictly on the correct physical side. -/
module
public import GeneralMultibrot.ActualALOuterCollarRaise
@[expose] public section
noncomputable section
open Set Filter Topology Complex Function unitInterval
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalCoreArea
namespace GeneralMultibrot.ActualALOuterCollarRetraction
set_option maxHeartbeats 1600000

theorem actual_outer_all_contour_values {X D:Set ℂ}{N:Filter ℂ}{P:ℂ→ℂ}{h r:ℝ}
    (A:AF X N P h)(hr:0<r)(hrh:r<h)
    (hFront:frontier D=(fun t:ℝ=>P ((t:ℂ)+(r:ℂ)*Complex.I)) '' Icc 0 1)(t:ℝ):
    P ((t:ℂ)+(r:ℂ)*Complex.I)∈frontier D:=by
  let n:ℤ:=⌊t⌋
  let u:ℝ:=t-(n:ℝ)
  have hu:u∈Icc (0:ℝ) 1:=⟨sub_nonneg.mpr (Int.floor_le _),(Int.fract_lt_one _).le⟩
  have hS:(u:ℂ)+(r:ℂ)*Complex.I∈S h:=by simp[S,hr,hrh]
  rw[hFront]
  refine ⟨u,hu,?_⟩
  have he:(t:ℂ)+(r:ℂ)*Complex.I=((u:ℂ)+(r:ℂ)*Complex.I)+(n:ℂ):=by dsimp[u];push_cast;ring
  rw[he,A.per hS]


theorem actual_outer_closure_nested {U V W:Set ℂ}{P:ℂ→ℂ}{r R:ℝ}
    (hr:0<r)(hrR:2*r<R)(hW:TauCeti.IsJordanDomain W)
    (hVU:closure V⊆U)(hVe:U\closure V=P '' S R)(hWe:U\closure W=P '' S r)
    (hWFr:frontier W=(fun t:ℝ=>P ((t:ℂ)+(r:ℂ)*Complex.I)) '' Icc 0 1):
    closure V⊆W:=by
  intro w hw
  have hwU:=hVU hw
  have hwcl:w∈closure W:=by
    by_contra hn
    have hExt:w∈P '' S r:=hWe ▸ (show w∈U\closure W from ⟨hwU,hn⟩)
    have he:w∈P '' S R:=image_mono (show S r⊆S R from fun z hz=>⟨hz.1,by linarith [hz.2]⟩) hExt
    exact (hVe.symm ▸ he).2 hw
  by_contra hn
  have hfr:w∈frontier W:=hW.isOpen.frontier_eq.symm ▸ ⟨hwcl,hn⟩
  rw [hWFr] at hfr
  obtain ⟨t,ht,rfl⟩:=hfr
  have he:P ((t:ℂ)+(r:ℂ)*Complex.I)∈P '' S R:=
    ⟨(t:ℂ)+(r:ℂ)*Complex.I,by simp [S,hr,show r<R by linarith],rfl⟩
  exact (hVe.symm ▸ he).2 hw

theorem actual_outer_middle_nested {U V W:Set ℂ}{P:ℂ→ℂ}{r R:ℝ}
    (hr:0<r)(hrR:2*r<R)(hW:TauCeti.IsJordanDomain W)
    (hVU:closure V⊆U)(hVe:U\closure V=P '' S R)(hWe:U\closure W=P '' S (2*r))
    (hWFr:frontier W=(fun t:ℝ=>P ((t:ℂ)+(((2*r:ℝ):ℂ))*Complex.I)) '' Icc 0 1):
    closure V⊆W:=by
  intro w hw
  have hU:=hVU hw
  have hcl:w∈closure W:=by
    by_contra hn
    have hE:w∈P '' S (2*r):=hWe ▸ (show w∈U\closure W from ⟨hU,hn⟩)
    exact (hVe.symm ▸ (image_mono (show S (2*r)⊆S R from fun z hz=>⟨hz.1,hz.2.trans hrR⟩) hE)).2 hw
  by_contra hn
  have hfr:w∈frontier W:=hW.isOpen.frontier_eq.symm ▸ ⟨hcl,hn⟩
  rw [hWFr] at hfr
  obtain ⟨t,ht,rfl⟩:=hfr
  have hE:P ((t:ℂ)+(((2*r:ℝ):ℂ))*Complex.I)∈P '' S R:=
    ⟨(t:ℂ)+(((2*r:ℝ):ℂ))*Complex.I,by simp [S,show 0<2*r by linarith,hrR],rfl⟩
  exact (hVe.symm ▸ hE).2 hw

theorem actual_inside_above {U Y V W:Set ℂ}{P:ℂ→ℂ}{h r R:ℝ}
    (A:AF Y (outerF U) P h)(hY:Y⊆U)(hr:0<r)(hrR:2*r<R)(hRh:R<h)
    (hFib:∀z∈S R,∀w∈S R,P z=P w→∃n:ℤ,w=z+n)
    (hW:TauCeti.IsJordanDomain W)(hVe:U\closure V=P '' S R)
    (hWe:U\closure W=P '' S r)
    (hWFr:frontier W=(fun t:ℝ=>P ((t:ℂ)+(r:ℂ)*Complex.I)) '' Icc 0 1)
    {z:ℂ}(hz:z∈S R)(hzi:r<z.im):P z∈W:=by
  have hU:P z∈U:=hY (A.maps ⟨hz.1,hz.2.trans hRh⟩)
  have hcl:P z∈closure W:=by
    by_contra hn
    obtain ⟨w,hw,he⟩:=hWe ▸ (show P z∈U\closure W from ⟨hU,hn⟩)
    obtain ⟨n,hn⟩:=hFib z hz w ⟨hw.1,by linarith [hw.2]⟩ he.symm
    have him:=congrArg Complex.im hn
    simp at him
    linarith [hw.2]
  by_contra hn
  have hfr:P z∈frontier W:=hW.isOpen.frontier_eq.symm ▸ ⟨hcl,hn⟩
  rw [hWFr] at hfr
  obtain ⟨t,ht,he⟩:=hfr
  obtain ⟨n,hn⟩:=hFib z hz ((t:ℂ)+(r:ℂ)*Complex.I)
    (by simp [S,hr,show r<R by linarith]) he.symm
  have him:=congrArg Complex.im hn
  simp at him
  linarith

end GeneralMultibrot.ActualALOuterCollarRetraction
