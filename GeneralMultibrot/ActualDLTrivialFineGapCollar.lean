/-
Private general-degree Multibrot H4′. A genuinely marked
flower-trivial gap is truncated in its actual fine universal
strip at low endpoints. The strip is simply connected and the
low region path connected. The exact projected middle admits
a collar replacement rel endpoints; lifting it in the old
surface keeps the same physical attached collar component.
-/
module
public import GeneralMultibrot.ActualDLAttachedPrefixLabels
public import GeneralMultibrot.CanonicalFanHop

@[expose] public section
open Set Filter Topology Function unitInterval
noncomputable section
namespace GeneralMultibrot.ActualDLAttachedPrefixLabels
set_option maxHeartbeats 1900000

/-- The actual fine projected middle is homotopic relative to
its physical endpoints to a path in the old collar. The fine
surface need only be simply connected; its physical projection
may be a noninjective immersion. -/
theorem actual_truncated_fine_gap_collar {X Y E:Type*}
    [TopologicalSpace X][TopologicalSpace Y][TopologicalSpace E][SimplyConnectedSpace E]
    {p:X→Y}(hp:IsCoveringMap p){P:E→Y}(hP:Continuous P)
    {O:Set Y}{L:Set E}(hL:IsPathConnected L)(hLO:MapsTo P L O)
    {u v:X}(α:Path u v){a b:E}(β:Path a b)
    (ha:a∈L)(hb:b∈L)(hRel:∀t:I,p (α t)=P (β t)):
    v∈connectedComponentIn (p⁻¹' O) u:=by
  obtain ⟨η,hη⟩:=hL.joinedIn a ha b hb
  let γ:C(I,Y):=(⟨p,hp.continuous⟩:C(X,Y)).comp α.toContinuousMap
  let δ:C(I,Y):=(⟨P,hP⟩:C(E,Y)).comp η.toContinuousMap
  have hEq:γ=(ContinuousMap.comp ⟨P,hP⟩ β.toContinuousMap):=by ext t;exact hRel t
  have hHom:γ.HomotopicRel δ {0,1}:=by
    rw [hEq]
    exact ContinuousMap.HomotopicRel.comp_continuousMap (SimplyConnectedSpace.paths_homotopic β η) ⟨P,hP⟩
  have hSame:=actual_truncated_trivial_gap_collar hp α.toContinuousMap δ (fun t=>hLO (hη t)) hHom
  simpa only [Path.coe_toContinuousMap,α.source,α.target] using hSame

/-- The two actual compact contact endpoints of a flower-trivial
gap stay on the same lifted collar component. The prefix and
suffix are the literal original small-tail paths in the old
collar, the middle is the actual chosen fine strip subpath. -/
theorem actual_complete_trivial_fine_gap_same_collar {X Y E:Type*}
    [TopologicalSpace X][TopologicalSpace Y][TopologicalSpace E][SimplyConnectedSpace E]
    {p:X→Y}(hp:IsCoveringMap p){P:E→Y}(hP:Continuous P)
    {O:Set Y}{L:Set E}(hL:IsPathConnected L)(hLO:MapsTo P L O)
    {x y u v:X}(pre:Path x u)(mid:Path u v)(post:Path v y)
    (hPre:∀t:I,p (pre t)∈O)(hPost:∀t:I,p (post t)∈O)
    {a b:E}(β:Path a b)(ha:a∈L)(hb:b∈L)(hMid:∀t:I,p (mid t)=P (β t)):
    y∈connectedComponentIn (p⁻¹' O) x:=by
  let C:=p⁻¹' O
  have hPreSub:range pre⊆C:=by rintro _ ⟨t,rfl⟩;exact hPre t
  have hPostSub:range post⊆C:=by rintro _ ⟨t,rfl⟩;exact hPost t
  have hUx:u∈connectedComponentIn C x:=
    (isPreconnected_range pre.continuous).subset_connectedComponentIn ⟨0,pre.source⟩ hPreSub ⟨1,pre.target⟩
  have hVu:=actual_truncated_fine_gap_collar hp hP hL hLO mid β ha hb hMid
  have hYv:y∈connectedComponentIn C v:=
    (isPreconnected_range post.continuous).subset_connectedComponentIn ⟨0,post.source⟩ hPostSub ⟨1,post.target⟩
  rw [connectedComponentIn_eq hUx,connectedComponentIn_eq hVu]
  exact hYv

/-- Initial ideal endpoint variant. The actual initial truncated
point is already on its known attached collar; only the compact
middle and terminal contact tail are needed. No point of the
ideal boundary is treated as lying in the open covering surface. -/
theorem actual_first_trivial_fine_gap_same_collar {X Y E:Type*}
    [TopologicalSpace X][TopologicalSpace Y][TopologicalSpace E][SimplyConnectedSpace E]
    {p:X→Y}(hp:IsCoveringMap p){P:E→Y}(hP:Continuous P)
    {O:Set Y}{L:Set E}(hL:IsPathConnected L)(hLO:MapsTo P L O)
    {x y u v:X}(hu:u∈connectedComponentIn (p⁻¹' O) x)
    (mid:Path u v)(post:Path v y)(hPost:∀t:I,p (post t)∈O)
    {a b:E}(β:Path a b)(ha:a∈L)(hb:b∈L)(hMid:∀t:I,p (mid t)=P (β t)):
    y∈connectedComponentIn (p⁻¹' O) x:=by
  have hVu:=actual_truncated_fine_gap_collar hp hP hL hLO mid β ha hb hMid
  have hPostSub:range post⊆p⁻¹' O:=by rintro _ ⟨t,rfl⟩;exact hPost t
  have hy:y∈connectedComponentIn (p⁻¹' O) v:=
    (isPreconnected_range post.continuous).subset_connectedComponentIn ⟨0,post.source⟩ hPostSub ⟨1,post.target⟩
  rw [connectedComponentIn_eq hu,connectedComponentIn_eq hVu]
  exact hy

end GeneralMultibrot.ActualDLAttachedPrefixLabels
