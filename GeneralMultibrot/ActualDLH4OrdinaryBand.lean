/-
Actual H4 ordinary real base interval. The literal original
canonical core leaf and its actual periodic middle's returned
lower mark both lie in the SAME real ordinary interval of width
at most one. This constructs the source DL6.1–6.2 foot interval
without identifying arbitrary conformal angular coordinates.
-/
module
public import GeneralMultibrot.ActualDLSelectedH4Family
public import GeneralMultibrot.BoundedMarkingCore

@[expose] public section
open Set Filter Topology Function Complex unitInterval
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalQuadCore (S pt_ev bx_pt)
open GeneralMultibrot.FoliatedRectangleFlow (Bx)
open GeneralMultibrot.CanonicalJointOpenLift
open GeneralMultibrot.CanonicalActualALCoverPinning
noncomputable section
namespace GeneralMultibrot.ActualDLRealAttachment
set_option maxHeartbeats 1600000

/-- Every point on the bottom side of the actual canonical
rectangle has its exact original real ordinary lift. -/
theorem actual_marked_lower_at_rect_position {ι:Type*}{Y:Set ℂ}{N:ι→Filter ℂ}{P:ι→ℂ→ℂ}{h:ι→ℝ}
    {H:Sys Y N P h}{a:Arc P h}(M:MarkedFlower H a)
    {x:ℝ}(hx:x∈Ioo 0 M.R.W):
    ∃u:ℝ,M.lower u=x∧
      Tendsto (fun t:ℝ=>M.R.Φ ((x:ℂ)+t*Complex.I)) (𝓝[>] (0:ℝ)) (𝓝[S (h a.e)] (u:ℂ)):=by
  obtain ⟨u,hu⟩:=M.R.q.start _ hx
  have hu':Tendsto (fun t:ℝ=>M.R.Φ ((x:ℂ)+t*Complex.I)) (𝓝[>] (0:ℝ)) (𝓝[S (h a.e)] (u:ℂ)):=by
    refine tendsto_nhdsWithin_iff.mpr ⟨hu,?_⟩
    exact (pt_ev hx).1.mono fun t ht=>M.R.q.m ht
  have h:= (M.lowerLim u).comp hu'
  have hId: (fun t:ℝ=>M.R.Ψ (M.R.Φ ((x:ℂ)+t*Complex.I)))=ᶠ[𝓝[>] 0] (fun t:ℝ=>(x:ℂ)+t*Complex.I):=by
    filter_upwards [(pt_ev hx).1] with t ht
    exact M.R.q.l _ ht
  have hc:Continuous (fun t:ℝ=>(x:ℂ)+t*Complex.I):=by fun_prop
  have hlim:Tendsto (fun t:ℝ=>(x:ℂ)+t*Complex.I) (𝓝[>] (0:ℝ)) (𝓝 (x:ℂ)):=by
    simpa using (hc.continuousAt (x:=(0:ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  exact ⟨u,Complex.ofReal_injective (tendsto_nhds_unique (h.congr' hId) hlim),hu'⟩

/-- The actual whole trimmed canonical bottom occupies an ordinary
real interval of width at most one, including the limiting two
vertical edges. Every retained corner mark is strictly inside. -/
theorem actual_marked_core_base_interval {ι:Type*}{Y:Set ℂ}{N:ι→Filter ℂ}{P:ι→ℂ→ℂ}{h:ι→ℝ}
    {H:Sys Y N P h}{a:Arc P h}(M:MarkedFlower H a)(hW:5<M.R.W):
    ∃l r:ℝ,M.lower l=1∧M.lower r=M.R.W-1∧l<r∧r-l≤1∧
      ∀x:ℝ,M.lower x∈Ioo 1 (M.R.W-1)↔x∈Ioo l r:=by
  obtain ⟨l,hl,_⟩:=actual_marked_lower_at_rect_position M (show (1:ℝ)∈Ioo 0 M.R.W from ⟨by norm_num,by linarith⟩)
  obtain ⟨r,hr,_⟩:=actual_marked_lower_at_rect_position M (show M.R.W-1∈Ioo 0 M.R.W from ⟨by linarith,by linarith⟩)
  have hlr:l<r:=M.lowerMono.lt_iff_lt.1 (by rw [hl,hr];linarith)
  have hI:∀x:ℝ,M.lower x∈Ioo 1 (M.R.W-1)↔x∈Ioo l r:=by
    intro x
    rw [←hr,←hl]
    exact ⟨fun h=>⟨M.lowerMono.lt_iff_lt.1 h.1,M.lowerMono.lt_iff_lt.1 h.2⟩,
      fun h=>⟨M.lowerMono h.1,M.lowerMono h.2⟩⟩
  have hSpan:r-l≤1:=by
    by_contra! hn
    let ε:ℝ:=(r-l-1)/4
    have hε:0<ε:=by dsimp [ε];linarith
    have hx:l+ε∈Ioo l r:=⟨by linarith,by dsimp [ε];linarith⟩
    have hy:r-ε∈Ioo l r:=⟨by dsimp [ε];linarith,by linarith⟩
    have h:=M.lowerTurn _ _ ((hI _).2 hx) ((hI _).2 hy)
    have hh:1<r-ε-(l+ε):=by dsimp [ε];linarith
    have h' := le_abs_self (r-ε-(l+ε))
    rw [abs_sub_comm] at h
    linarith
  exact ⟨l,r,hl,hr,hlr,hSpan,hI⟩

/-- A genuine degree-one ordinary mark change transports this
whole base interval and its width-one property to local real
ordinary coordinates. The chosen physical anchor supplies the
one common normalization. -/
theorem actual_H4_transport_base_interval {g:ℝ→ℝ}(gm:StrictMono g)(gs:Surjective g)
    (gp:∀x,g (x+1)=g x+1){l r:ℝ}(hlr:l<r)(hSpan:r-l≤1)(anchor:ℝ):
    ∃u v:ℝ,g (u+anchor)=l∧g (v+anchor)=r∧u<v∧v-u≤1∧
      (∀x:ℝ,g x∈Ioo l r↔x-anchor∈Ioo u v)∧
      ((-18≤u∧v≤18)∨17<u∨v< -17):=by
  obtain ⟨u,hu⟩:=gs l
  obtain ⟨v,hv⟩:=gs r
  have huv:u<v:=gm.lt_iff_lt.1 (by rw [hu,hv];exact hlr)
  have hWidth:v≤u+1:=gm.le_iff_le.1 (by rw [gp,hu,hv];linarith)
  refine ⟨u-anchor,v-anchor,?_,?_,by linarith,by linarith,?_,?_⟩
  · rw [sub_add_cancel,hu]
  · rw [sub_add_cancel,hv]
  · intro x
    rw [←hu,←hv]
    exact ⟨fun h=>⟨by linarith [gm.lt_iff_lt.1 h.1],by linarith [gm.lt_iff_lt.1 h.2]⟩,
      fun h=>⟨gm (by linarith [h.1]),gm (by linarith [h.2])⟩⟩
  · exact GeneralMultibrot.BoundedMarkingCore.classify_foot_interval (by linarith: u-anchor≤v-anchor)
      (by linarith: (v-anchor)-(u-anchor)≤1)

end GeneralMultibrot.ActualDLRealAttachment
