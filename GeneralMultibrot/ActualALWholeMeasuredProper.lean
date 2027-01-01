/- The original measured vertical (not a replacement representative) is
upper/lower in its true chosen full canonical rectangle. Any literal
lower/lower lift of this same physical path is impossible by the
actual initial covered end and unique real deck. Source-only recovery. -/
module
public import GeneralMultibrot.CanonicalFullMarkedFlower
public import GeneralMultibrot.CanonicalActualIntrinsicPathUniqueness
public import GeneralMultibrot.CanonicalActualLeafALEndpoints
public import GeneralMultibrot.CanonicalActualGapMarkedClass
public import GeneralMultibrot.CanonicalActualJointOpenLift

@[expose] public section
open Set Filter Topology Complex Function unitInterval
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.FoliatedRectangleFlow
open GeneralMultibrot.CanonicalJointOpenLift
open GeneralMultibrot.CanonicalActualIntrinsicPathImage GeneralMultibrot.CanonicalActualIntrinsicPruningSet
open GeneralMultibrot.CanonicalActualIntrinsicPathUniqueness
noncomputable section
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option maxHeartbeats 2200000

/-- The actual same `D.q` full line gives a true proper path in the
upper/lower class, with no assumed continuation at the physical
Julia boundary. Only the already completed physical leaf is used. -/
theorem actual_AL_whole_measured_proper {ι:Type*}{Y:Set ℂ}{N:ι→Filter ℂ}{P:ι→ℂ→ℂ}{h:ι→ℝ}
    (H:Sys Y N P h){m:ℕ}{a:Fin m→Arc P h}(D:MeasuredCanonicalFamily H a)
    (k:Fin m)(M:FullMarkedFlower H (a k))(hr:D.R k=M.M.R){x:ℝ}(hx:x∈Ioo 0 (D.X k))
    (γ:C(I,ℂ))(hγ:∀r∈Ioo (0:I) 1,γ r=D.q k (linePt x (r:ℝ))):
    ∃α:ProperIdealPath (h (a k).e) 0 (h (a k).e) univ (a k).J,
      ∀r∈Ioo (0:I) 1,P (a k).e (α.path r)=γ r:=by
  have hX:D.X k=max 0 (M.M.R.W-2):=by rw [D.width_eq k,hr]
  have hPos:0<M.M.R.W-2:=by
    by_contra! hn
    rw [hX,max_eq_left hn] at hx
    exact (not_lt_of_ge hx.1.le) hx.2
  have hx':x+1∈Ioo 0 M.M.R.W:=by
    rw [hX,max_eq_right hPos.le] at hx
    exact ⟨by linarith [hx.1],by linarith [hx.2]⟩
  let w:ℝ→ℂ:=fun t=>linePt (x+1) t
  let ζ:=M.M.R.Φ∘w
  have hw:Continuous w:=by unfold w linePt;fun_prop
  have hm:MapsTo w (Ioo (0:ℝ) 1) (Bx M.M.R.W):=by
    intro t ht
    change (w t).re∈Ioo 0 M.M.R.W∧(w t).im∈Ioo (0:ℝ) 1
    simpa [w,linePt] using And.intro hx' ht
  have hL:Tendsto w (𝓝[>] (0:ℝ)) (𝓝[Bx M.M.R.W] ((x+1:ℝ):ℂ)):=by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa [w,linePt] using (hw.continuousAt (x:=(0:ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht using hm ht
  have hR:Tendsto w (𝓝[<] (1:ℝ)) (𝓝[Bx M.M.R.W] (((x+1:ℝ):ℂ)+Complex.I)):=by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa [w,linePt] using (hw.continuousAt (x:=(1:ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsLT one_pos] with t ht using hm ht
  obtain ⟨u,hu⟩:=M.lowForward _ hx'
  obtain ⟨v,hv,hv'⟩:=M.highForward _ hx'
  obtain ⟨α,hα0,hα1,hα⟩:=actual_complete_strip_path (e:=0) (f:=h (a k).e)
    (M.M.R.q.d.continuousOn.comp hw.continuousOn hm) (M.M.R.q.m.comp hm)
    (hu.comp hL) (hv'.comp hR) (by simp) (by simp)
  have hvJ:(α.path 1).re∈(a k).J:=by rw [hα1];simpa using hv
  let β:ProperIdealPath (h (a k).e) 0 (h (a k).e) univ (a k).J:=
    ⟨α.path,α.interior,α.start,hvJ,α.finish.2⟩
  refine ⟨β,?_⟩
  intro r hri
  change P (a k).e (α.path r)=γ r
  rw [hα r hri,hγ r hri,D.chart_eq k,hr]
  change P (a k).e (M.M.R.Φ (w (r:ℝ)))=P (a k).e (M.M.R.Φ (linePt x (r:ℝ)+1))
  have hEq:w (r:ℝ)=linePt x (r:ℝ)+1:=by unfold w linePt;push_cast;ring
  rw [hEq]

/-- One literal upper/lower proper curve cannot also be a
lower/lower curve, including a nontrivial peripheral winding.
Exact full-path deck equality rules out changing the terminal type. -/
theorem actual_AL_whole_upper_no_lower_lower {ι:Type*}{Y:Set ℂ}{N:ι→Filter ℂ}
    {P:ι→ℂ→ℂ}{h:ι→ℝ}(H:Sys Y N P h){e f:ι}{J K J' K':Set ℝ}
    (α:ProperIdealPath (h e) 0 (h e) J K)(β:ProperIdealPath (h f) 0 0 J' K')
    (hEq:∀r∈Ioo (0:I) 1,P e (α.path r)=P f (β.path r)):False:=by
  obtain ⟨_,n,hn⟩:=actual_equal_proper_initial_deck H α β hEq
  have hi:=congrArg Complex.im (hn 1)
  have hz:(0:ℝ)=h e:=by simpa [α.finish.2,β.finish.2] using hi
  exact (ne_of_gt (H.pos e)) hz.symm

end GeneralMultibrot.ActualALMeasuredSelection
