if _G.FontLib and _G.FontLib.Unload then pcall(_G.FontLib.Unload, _G.FontLib) end

local FontLib = { Fonts = {}, Stats = { built = 0, loaded = 0, reused = 0, images = 0 } }

local floor, min, max = math.floor, math.min, math.max
local band, bxor, rshift = bit32.band, bit32.bxor, bit32.rshift
local char, byte, format = string.char, string.byte, string.format
local V2 = Vector2.new
local Stats = FontLib.Stats

local MAX_IMAGES = 900
local MAX_SHAPES = 1500
local WARM_FRAMES = 3
local AWAY = V2(-4000, -4000)

local Png = {}
do
    local T = {}
    for i = 0, 255 do
        local c = i
        for _ = 1, 8 do
            c = band(c, 1) == 1 and bxor(0xEDB88320, rshift(c, 1)) or rshift(c, 1)
        end
        T[i] = c
    end
    local function be32(n)
        return char(band(rshift(n, 24), 255), band(rshift(n, 16), 255), band(rshift(n, 8), 255), band(n, 255))
    end
    local function chunk(kind, data)
        local all = kind .. data
        local c = 0xFFFFFFFF
        for i = 1, #all, 128 do
            local part = { byte(all, i, min(i + 127, #all)) }
            for k = 1, #part do c = bxor(T[band(bxor(c, part[k]), 255)], rshift(c, 8)) end
        end
        return be32(#data) .. all .. be32(bxor(c, 0xFFFFFFFF))
    end
    local SIGN = char(137, 80, 78, 71, 13, 10, 26, 10)
    local TAIL = chunk("IEND", "")

    function Png.shape(w, h, px)
        local rows, a, b = {}, 1, 0
        local wide = floor((w + 3) / 4)
        for y = 0, h - 1 do
            local row, at = { 0 }, y * w
            for k = 0, wide - 1 do
                local i = at + k * 4
                local left = w - k * 4
                row[k + 2] = (px[i + 1] or 0) * 64
                    + (left > 1 and px[i + 2] or 0) * 16
                    + (left > 2 and px[i + 3] or 0) * 4
                    + (left > 3 and px[i + 4] or 0)
            end
            for k = 1, #row do
                a = a + row[k]
                b = b + a
            end
            a, b = a % 65521, b % 65521
            local text = {}
            for k = 1, #row, 128 do text[#text + 1] = char(table.unpack(row, k, min(k + 127, #row))) end
            rows[y + 1] = table.concat(text)
        end
        local raw = table.concat(rows)
        local out, at, total = { char(120, 1) }, 1, #raw
        while at <= total do
            local n = min(65535, total - at + 1)
            local inv = 65535 - n
            out[#out + 1] = char(at + n > total and 1 or 0, n % 256, floor(n / 256), inv % 256, floor(inv / 256))
            out[#out + 1] = string.sub(raw, at, at + n - 1)
            at = at + n
        end
        out[#out + 1] = be32(b * 65536 + a)
        return SIGN .. chunk("IHDR", be32(w) .. be32(h) .. char(2, 3, 0, 0, 0)), chunk("IDAT", table.concat(out)) .. TAIL
    end

    local palettes, count = {}, 0
    function Png.palette(r, g, b, key)
        local p = palettes[key]
        if not p then
            if count > 512 then palettes, count = {}, 0 end
            p = chunk("PLTE", char(0, 0, 0, 0, 0, 0, r, g, b)) .. chunk("tRNS", char(0, 255, 255))
            palettes[key] = p
            count = count + 1
        end
        return p
    end
end

function FontLib:AddFont(data)
    local name, height, capTop, capEnd, body = string.match(data, "^([^|]+)|(%d+)|(%d+)|(%d+)|(.+)$")
    assert(name, "bad font data")
    local font = { name = name, height = tonumber(height), capTop = tonumber(capTop), capEnd = tonumber(capEnd), glyphs = {}, shapes = {}, count = 0 }
    for entry in string.gmatch(body, "[^;]+") do
        local code, adv, x, w, y, rows = string.match(entry, "^(%d+),(%d+),(-?%d+),(%d+),?(%d*),?(.*)$")
        code, adv, x, w, y = tonumber(code), tonumber(adv), tonumber(x), tonumber(w), tonumber(y)
        local fill, edge = {}, {}
        if w > 0 then
            local on = {}
            local line = y
            for hex in string.gmatch(rows, "[^%.]+") do
                local v = tonumber(hex, 16)
                for k = 0, w - 1 do
                    if band(rshift(v, w - 1 - k), 1) == 1 then
                        fill[#fill + 1] = { x + k, line }
                        on[(line + 1) * 256 + x + k + 8] = true
                    end
                end
                line = line + 1
            end
            local done = {}
            for _, p in ipairs(fill) do
                for dy = -1, 1 do
                    for dx = -1, 1 do
                        local key = (p[2] + dy + 1) * 256 + p[1] + dx + 8
                        if not on[key] and not done[key] then
                            done[key] = true
                            edge[#edge + 1] = { p[1] + dx, p[2] + dy }
                        end
                    end
                end
            end
        end
        font.glyphs[code] = { adv = adv, fill = fill, edge = edge }
    end
    self.Fonts[name] = font
    self.Default = self.Default or name
    return font
end

local function codes(font, text)
    local list, wide, ok = {}, 0, true
    local good = pcall(function()
        for _, c in utf8.codes(text) do
            local g = font.glyphs[c]
            if not g then ok = false end
            g = g or font.glyphs[63]
            list[#list + 1] = g
            wide = wide + g.adv
        end
    end)
    if not good then return {}, 0, false end
    return list, wide, ok
end

local function shapeOf(font, text, outline, scale)
    local key = text .. (outline and "\1" or "\2") .. scale
    local s = font.shapes[key]
    if s then return s end
    if font.count > MAX_SHAPES then font.shapes, font.count = {}, 0 end
    local list, wide, ok = codes(font, text)
    s = { ok = ok, wide = wide * scale }
    if ok and wide > 0 then
        local w, h = wide + 3, font.height + 2
        local px = table.create(w * h, 0)
        local pen = 1
        if outline then
            for _, g in ipairs(list) do
                for _, p in ipairs(g.edge) do
                    local x = pen + p[1]
                    if x >= 0 and x < w then px[(p[2] + 1) * w + x + 1] = 1 end
                end
                pen = pen + g.adv
            end
            pen = 1
        end
        for _, g in ipairs(list) do
            for _, p in ipairs(g.fill) do
                local x = pen + p[1]
                if x >= 0 and x < w then px[(p[2] + 1) * w + x + 1] = 2 end
            end
            pen = pen + g.adv
        end
        if scale > 1 then
            local big, bw = table.create(w * h * scale * scale, 0), w * scale
            for y = 0, h * scale - 1 do
                local from, to = floor(y / scale) * w, y * bw
                for x = 0, bw - 1 do big[to + x + 1] = px[from + floor(x / scale) + 1] end
            end
            px, w, h = big, bw, h * scale
        end
        s.w, s.h = w, h
        s.head, s.body = Png.shape(w, h, px)
        s.size = V2(w, h)
        Stats.built = Stats.built + 1
    end
    font.shapes[key] = s
    font.count = font.count + 1
    return s
end

local Free, FreeCount, Order = {}, 0, {}
local Warming, Images = {}, 0
local Live = {}
local oldest = 1

local function release(slot)
    if not slot.warm and slot.x ~= false then
        slot.x = false
        slot.o.Visible = false
    end
    local list = Free[slot.key]
    if not list then
        list = {}
        Free[slot.key] = list
    end
    list[#list + 1] = slot
    slot.free = true
    slot.stamp = (slot.stamp or 0) + 1
    FreeCount = FreeCount + 1
    if oldest > 512 or #Order > 6000 then
        local kept = {}
        for i = oldest, #Order do
            local e = Order[i]
            if e[1].free and e[1].stamp == e[2] then kept[#kept + 1] = e end
        end
        Order, oldest = kept, 1
    end
    Order[#Order + 1] = { slot, slot.stamp }
end

local function unfree(slot)
    local list = Free[slot.key]
    for i = #list, 1, -1 do
        if list[i] == slot then
            table.remove(list, i)
            break
        end
    end
    if #list == 0 then Free[slot.key] = nil end
    slot.free = false
    FreeCount = FreeCount - 1
end

local function recycle()
    while oldest <= #Order do
        local e = Order[oldest]
        oldest = oldest + 1
        local slot = e[1]
        if slot.free and slot.stamp == e[2] then
            unfree(slot)
            return slot
        end
    end
    return nil
end

local function acquire(key, shape, r, g, b, colorKey)
    local list = Free[key]
    if list then
        local slot = list[#list]
        unfree(slot)
        Stats.reused = Stats.reused + 1
        return slot
    end
    local slot = Images >= MAX_IMAGES and recycle() or nil
    if not slot then
        slot = { o = Drawing.new("Image"), x = false }
        slot.o.Visible = false
        Images = Images + 1
        Stats.images = Images
    end
    slot.key, slot.z, slot.a = key, nil, nil
    slot.o.Data = shape.head .. Png.palette(r, g, b, colorKey) .. shape.body
    slot.o.Size = shape.size
    slot.o.Position = AWAY
    slot.o.Visible = true
    slot.x, slot.warm = nil, WARM_FRAMES
    Warming[slot] = true
    Stats.loaded = Stats.loaded + 1
    return slot
end

local Methods = {}

local function place(t)
    local p = t.p
    local slot = t.slot
    if t.native then
        t.native.Position = p
        return
    end
    if not slot or not p then return end
    local s = slot.shape
    local x = t.center and p.X - s.wide / 2 or p.X
    slot.o.Position = V2(floor(x + 0.5) - t.scale, floor(p.Y + 0.5) + (2 - t.font.capTop - 1) * t.scale)
end

local function dress(t, slot)
    if slot.z ~= t.z then
        slot.z = t.z
        slot.o.ZIndex = t.z
    end
    if slot.a ~= t.alpha then
        slot.a = t.alpha
        slot.o.Transparency = t.alpha
    end
end

local function reveal(t, slot)
    local old = t.slot
    t.slot, t.next = slot, nil
    dress(t, slot)
    place(t)
    if slot.x ~= true then
        slot.x = true
        slot.o.Visible = true
    end
    if old and old ~= slot then release(old) end
end

local function dropImages(t)
    if t.next then
        release(t.next)
        t.next = nil
    end
    if t.slot then
        release(t.slot)
        t.slot = nil
    end
end

local function update(t)
    t.dirty = false
    if not t.visible or t.text == "" then
        dropImages(t)
        if t.native then t.native.Visible = false end
        return
    end
    local shape = shapeOf(t.font, t.text, t.outline, t.scale)
    if not shape.ok then
        dropImages(t)
        if not t.native then t.native = Drawing.new("Text") end
        local n = t.native
        n.Text, n.Color, n.Center, n.Outline = t.text, t.color, t.center, t.outline
        n.Size, n.Font, n.ZIndex, n.Transparency = 13 * t.scale, 0, t.z, t.alpha
        if t.p then n.Position = t.p end
        n.Visible = true
        return
    end
    if t.native then
        t.native:Remove()
        t.native = nil
    end
    if not shape.w then return dropImages(t) end
    local key = t.font.name .. t.colorKey .. (t.outline and "o" or "n") .. t.scale .. t.text
    if t.slot and t.slot.key == key then
        if t.next then
            release(t.next)
            t.next = nil
        end
        return
    end
    if t.next then
        if t.next.key == key then return end
        release(t.next)
        t.next = nil
    end
    local slot = acquire(key, shape, t.r, t.g, t.b, t.colorKey)
    slot.shape = shape
    if slot.warm then t.next = slot else reveal(t, slot) end
end

local Set = {}
function Set.Text(t, v)
    v = tostring(v)
    if t.text ~= v then
        t.text = v
        update(t)
    end
end
function Set.Color(t, v)
    local r, g, b = floor(v.R * 255 + 0.5), floor(v.G * 255 + 0.5), floor(v.B * 255 + 0.5)
    if r ~= t.r or g ~= t.g or b ~= t.b then
        t.color, t.r, t.g, t.b = v, r, g, b
        t.colorKey = format("%02x%02x%02x", r, g, b)
        update(t)
    end
end
function Set.Position(t, v)
    t.p = v
    place(t)
end
function Set.Visible(t, v)
    v = v == true
    if t.visible ~= v then
        t.visible = v
        update(t)
    end
end
function Set.Center(t, v)
    t.center = v == true
    if t.native then t.native.Center = t.center end
    place(t)
end
function Set.Outline(t, v)
    v = v == true
    if t.outline ~= v then
        t.outline = v
        update(t)
    end
end
function Set.Transparency(t, v)
    if t.alpha ~= v then
        t.alpha = v
        if t.slot then dress(t, t.slot) end
        if t.native then t.native.Transparency = v end
    end
end
function Set.ZIndex(t, v)
    if t.z ~= v then
        t.z = v
        if t.slot then dress(t, t.slot) end
        if t.native then t.native.ZIndex = v end
    end
end
function Set.Scale(t, v)
    v = max(1, floor(tonumber(v) or 1))
    if t.scale ~= v then
        t.scale = v
        update(t)
        place(t)
    end
end
function Set.Font(t, v)
    local font = FontLib.Fonts[v]
    if font and font ~= t.font then
        t.font = font
        update(t)
    end
end

local Read = { Text = "text", Color = "color", Position = "p", Visible = "visible", Center = "center", Outline = "outline", Transparency = "alpha", ZIndex = "z", Scale = "scale" }

function Methods.Remove(self)
    local t = rawget(self, "_t")
    if not Live[t] then return end
    Live[t] = nil
    dropImages(t)
    if t.native then
        t.native:Remove()
        t.native = nil
    end
end
Methods.Destroy = Methods.Remove

local Meta = {
    __index = function(self, k)
        local m = Methods[k]
        if m then return m end
        local t = rawget(self, "_t")
        if k == "TextBounds" then
            local _, wide = codes(t.font, t.text)
            return V2(wide * t.scale, t.font.height * t.scale)
        end
        if k == "Font" then return t.font.name end
        return Read[k] and t[Read[k]]
    end,
    __newindex = function(self, k, v)
        local t = rawget(self, "_t")
        local f = Set[k]
        if f and Live[t] then f(t, v) end
    end,
}

function FontLib:New(fontName)
    local font = self.Fonts[fontName or self.Default]
    assert(font, "unknown font " .. tostring(fontName))
    local t = {
        font = font, text = "", color = Color3.fromRGB(255, 255, 255), r = 255, g = 255, b = 255, colorKey = "ffffff",
        visible = false, center = false, outline = false, alpha = 1, z = 1, scale = 1,
    }
    Live[t] = true
    return setmetatable({ _t = t }, Meta)
end

function FontLib:Width(text, fontName, scale)
    local _, wide = codes(self.Fonts[fontName or self.Default], text)
    return wide * (scale or 1)
end

local function step()
    if not next(Warming) then return end
    for slot in pairs(Warming) do
        slot.warm = slot.warm - 1
        if slot.warm <= 0 then
            slot.warm = nil
            Warming[slot] = nil
            if slot.free then
                slot.o.Visible = false
                slot.x = false
            end
        end
    end
    for t in pairs(Live) do
        local slot = t.next
        if slot and not slot.warm then reveal(t, slot) end
    end
end

local Connection = game:GetService("RunService").RenderStepped:Connect(function()
    local ok, err = pcall(step)
    if not ok then warn("[font lib] " .. tostring(err)) end
end)

function FontLib:Unload()
    if Connection then
        Connection:Disconnect()
        Connection = nil
    end
    for t in pairs(Live) do
        if t.next then release(t.next) t.next = nil end
        if t.slot then release(t.slot) t.slot = nil end
        if t.native then t.native:Remove() t.native = nil end
    end
    Live, Warming = {}, {}
    for _, list in pairs(Free) do
        for _, slot in ipairs(list) do pcall(function() slot.o:Remove() end) end
    end
    Free, FreeCount, Order, Images, oldest = {}, 0, {}, 0, 1
    if _G.FontLib == FontLib then _G.FontLib = nil end
end

FontLib:AddFont([[Tahoma|13|3|11|32,3,0,0;33,2,0,1,3,1.1.1.1.1.1.0.1;34,4,0,3,2,5.5.5;35,8,0,7,3,a.a.3f.14.14.7e.28.28;36,6,0,5,2,4.4.f.14.14.e.5.5.1e.4.4;37,11,0,10,3,188.248.250.190.26.29.49.46;38,8,0,7,3,30.48.48.32.4a.44.46.39;39,2,0,1,2,1.1.1;40,4,0,3,2,1.2.2.4.4.4.4.4.2.2.1;41,4,0,3,2,4.2.2.1.1.1.1.1.2.2.4;42,6,0,5,2,4.15.e.15.4;43,8,0,7,4,8.8.8.7f.8.8.8;44,3,0,2,9,1.1.1.2;45,4,0,3,7,7;46,2,0,1,9,1.1;47,4,0,3,2,1.1.1.2.2.2.2.2.4.4.4;48,6,0,5,3,e.11.11.11.11.11.11.e;49,4,0,3,3,2.6.2.2.2.2.2.7;50,6,0,5,3,e.11.1.2.4.8.10.1f;51,6,0,5,3,e.11.1.6.1.1.11.e;52,6,0,5,3,2.6.a.12.1f.2.2.2;53,6,0,5,3,1f.10.10.1e.1.1.11.e;54,6,0,5,3,6.8.10.1e.11.11.11.e;55,6,0,5,3,1f.1.2.2.4.4.8.8;56,6,0,5,3,e.11.11.e.11.11.11.e;57,6,0,5,3,e.11.11.11.f.1.2.c;58,2,0,1,5,1.1.0.0.1.1;59,3,0,2,5,1.1.0.0.1.1.1.2;60,7,0,6,4,1.6.18.20.18.6.1;61,8,0,7,6,7f.0.7f;62,7,0,6,4,20.18.6.1.6.18.20;63,5,0,4,3,e.1.1.2.4.4.0.4;64,10,0,9,3,7c.82.139.149.149.149.13e.80.78;65,7,0,6,3,c.c.12.12.12.3f.21.21;66,6,0,5,3,1e.11.11.1e.11.11.11.1e;67,7,0,6,3,f.10.20.20.20.20.10.f;68,7,0,6,3,3c.22.21.21.21.21.22.3c;69,6,0,5,3,1f.10.10.1e.10.10.10.1f;70,6,0,5,3,1f.10.10.1f.10.10.10.10;71,7,0,6,3,f.10.20.20.27.21.11.f;72,7,0,6,3,21.21.21.3f.21.21.21.21;73,4,0,3,3,7.2.2.2.2.2.2.7;74,5,0,4,3,7.1.1.1.1.1.1.e;75,6,0,5,3,11.12.14.18.18.14.12.11;76,5,0,4,3,8.8.8.8.8.8.8.f;77,8,0,7,3,63.63.55.55.49.49.41.41;78,7,0,6,3,31.31.29.29.25.25.23.23;79,8,0,7,3,1c.22.41.41.41.41.22.1c;80,6,0,5,3,1e.11.11.11.1e.10.10.10;81,8,0,7,3,1c.22.41.41.41.41.22.1c.4.3;82,7,0,6,3,3c.22.22.22.3c.24.22.21;83,6,0,5,3,f.10.10.e.1.1.1.1e;84,6,0,5,3,1f.4.4.4.4.4.4.4;85,7,0,6,3,21.21.21.21.21.21.21.1e;86,6,0,5,3,11.11.11.a.a.a.4.4;87,10,0,9,3,111.111.111.aa.aa.aa.44.44;88,6,0,5,3,11.11.a.4.4.a.11.11;89,6,0,5,3,11.11.a.a.4.4.4.4;90,6,0,5,3,1f.1.2.4.4.8.10.1f;91,4,0,3,2,7.4.4.4.4.4.4.4.4.4.7;92,4,0,3,2,4.4.4.2.2.2.2.2.1.1.1;93,4,0,3,2,7.1.1.1.1.1.1.1.1.1.7;94,8,0,7,3,8.14.22.41;95,7,0,6,12,3f;96,3,0,2,2,2.1;97,6,0,5,5,e.1.f.11.11.f;98,6,0,5,2,10.10.10.1e.11.11.11.11.1e;99,5,0,4,5,7.8.8.8.8.7;100,6,0,5,2,1.1.1.f.11.11.11.11.f;101,6,0,5,5,e.11.1f.10.11.e;102,4,0,3,2,3.4.4.7.4.4.4.4.4;103,6,0,5,5,f.11.11.11.11.f.1.e;104,6,0,5,2,10.10.10.1e.11.11.11.11.11;105,2,0,1,3,1.0.1.1.1.1.1.1;106,3,0,2,3,1.0.3.1.1.1.1.1.1.2;107,6,0,5,2,10.10.10.12.14.18.14.12.11;108,2,0,1,2,1.1.1.1.1.1.1.1.1;109,8,0,7,5,76.49.49.49.49.49;110,6,0,5,5,1e.11.11.11.11.11;111,6,0,5,5,e.11.11.11.11.e;112,6,0,5,5,1e.11.11.11.11.1e.10.10;113,6,0,5,5,f.11.11.11.11.f.1.1;114,4,0,3,5,5.6.4.4.4.4;115,5,0,4,5,7.8.c.3.1.e;116,4,0,3,3,4.4.7.4.4.4.4.3;117,6,0,5,5,11.11.11.11.11.f;118,6,0,5,5,11.11.a.a.4.4;119,8,0,7,5,49.49.55.55.22.22;120,6,0,5,5,11.a.4.4.a.11;121,6,0,5,5,11.11.a.a.4.4.8.8;122,5,0,4,5,f.1.2.4.8.f;123,5,0,4,2,1.2.2.2.2.c.2.2.2.2.1;124,2,0,1,2,1.1.1.1.1.1.1.1.1.1.1;125,5,0,4,2,8.4.4.4.4.3.4.4.4.4.8;126,8,0,7,6,31.49.46;161,2,0,1,3,1.0.1.1.1.1.1.1;162,6,0,5,3,4.4.f.14.14.14.14.f.4.4;163,6,0,5,3,7.8.8.8.1e.8.8.1f;164,6,0,5,5,11.e.a.e.11;165,6,0,5,3,11.a.a.4.4.1f.4.4;166,2,0,1,2,1.1.1.1.0.0.1.1.1.1.1;167,6,0,5,3,f.10.10.e.11.11.e.1.1.1e;168,4,0,3,3,5;169,10,0,9,3,7c.82.139.141.141.141.139.82.7c;170,5,0,4,3,e.1.7.9.7;171,6,0,5,5,5.a.14.a.5;172,7,0,6,7,3f.1.1.1;174,10,0,9,3,7c.82.139.125.139.129.125.82.7c;175,7,0,6,1,3f;176,5,0,4,3,6.9.9.6;177,8,0,7,3,8.8.8.7f.8.8.7f;178,4,0,3,3,6.1.1.2.7;179,4,0,3,3,6.1.2.1.6;180,3,0,2,2,1.2;181,6,0,5,5,11.11.11.11.13.1d.10.10;182,6,0,5,3,f.1d.1d.1d.d.5.5.5.5.5;183,2,0,1,5,1.1;184,7,3,3,10,1.6;185,4,0,3,3,2.6.2.2.7;186,5,0,4,3,6.9.9.9.6;187,6,0,5,5,14.a.5.a.14;188,10,0,9,3,84.188.88.92.96.2a.2f.42;189,10,0,9,3,84.188.88.96.91.21.22.47;190,10,0,9,3,1c4.28.c8.32.1d6.2a.2f.42;191,5,0,4,3,2.0.2.2.4.8.8.7;192,7,0,6,0,8.4.0.c.c.12.12.12.3f.21.21;193,7,0,6,0,4.8.0.c.c.12.12.12.3f.21.21;194,7,0,6,0,c.12.0.c.c.12.12.12.3f.21.21;195,7,0,6,0,1a.16.0.c.c.12.12.12.3f.21.21;196,7,0,6,1,12.0.c.c.12.12.12.3f.21.21;197,7,0,6,0,c.12.12.c.c.12.12.12.3f.21.21;198,10,0,9,3,7f.50.90.9e.f0.110.110.11f;199,7,0,6,3,f.10.20.20.20.20.10.f.2.c;200,6,0,5,0,4.2.0.1f.10.10.1e.10.10.10.1f;201,6,0,5,0,2.4.0.1f.10.10.1e.10.10.10.1f;202,6,0,5,0,6.9.0.1f.10.10.1e.10.10.10.1f;203,6,0,5,1,a.0.1f.10.10.1e.10.10.10.1f;204,4,0,3,0,4.2.0.7.2.2.2.2.2.2.7;205,4,0,3,0,1.2.0.7.2.2.2.2.2.2.7;206,5,0,4,0,6.9.0.e.4.4.4.4.4.4.e;207,4,0,3,1,5.0.7.2.2.2.2.2.2.7;208,8,0,7,3,3c.22.21.79.21.21.22.3c;209,7,0,6,0,1a.16.0.31.31.29.29.25.25.23.23;210,8,0,7,0,10.8.0.1c.22.41.41.41.41.22.1c;211,8,0,7,0,4.8.0.1c.22.41.41.41.41.22.1c;212,8,0,7,0,c.12.0.1c.22.41.41.41.41.22.1c;213,8,0,7,0,1a.16.0.1c.22.41.41.41.41.22.1c;214,8,0,7,1,14.0.1c.22.41.41.41.41.22.1c;215,7,1,5,5,11.a.4.a.11;216,8,0,7,3,1d.22.45.49.49.51.22.5c;217,7,0,6,0,8.4.0.21.21.21.21.21.21.21.1e;218,7,0,6,0,4.8.0.21.21.21.21.21.21.21.1e;219,7,0,6,0,c.12.0.21.21.21.21.21.21.21.1e;220,7,0,6,1,12.0.21.21.21.21.21.21.21.1e;221,6,0,5,0,2.4.0.11.11.a.a.4.4.4.4;222,6,0,5,3,10.10.1e.11.11.1e.10.10;223,6,0,5,3,e.11.11.16.11.11.11.16;224,6,0,5,2,4.2.0.e.1.f.11.11.f;225,6,0,5,2,2.4.0.e.1.f.11.11.f;226,6,0,5,2,6.9.0.e.1.f.11.11.f;227,6,0,5,2,d.b.0.e.1.f.11.11.f;228,6,0,5,3,a.0.e.1.f.11.11.f;229,6,0,5,1,6.9.9.6.e.1.f.11.11.f;230,10,0,9,5,ee.11.ff.110.119.e6;231,5,0,4,5,7.8.8.8.8.7.2.c;232,6,0,5,2,8.4.0.e.11.1f.10.11.e;233,6,0,5,2,2.4.0.e.11.1f.10.11.e;234,6,0,5,2,6.9.0.e.11.1f.10.11.e;235,6,0,5,3,a.0.e.11.1f.10.11.e;236,3,0,2,2,2.1.0.1.1.1.1.1.1;237,3,0,2,2,1.2.0.2.2.2.2.2.2;238,4,0,3,2,2.5.0.2.2.2.2.2.2;239,4,0,3,3,5.0.2.2.2.2.2.2;240,6,0,5,3,6.a.1.f.11.11.11.e;241,6,0,5,2,d.b.0.1e.11.11.11.11.11;242,6,0,5,2,8.4.0.e.11.11.11.11.e;243,6,0,5,2,2.4.0.e.11.11.11.11.e;244,6,0,5,2,6.9.0.e.11.11.11.11.e;245,6,0,5,2,d.b.0.e.11.11.11.11.e;246,6,0,5,3,a.0.e.11.11.11.11.e;247,8,0,7,4,8.8.0.7f.0.8.8;248,6,0,5,4,1.e.13.15.15.19.e.10;249,6,0,5,2,8.4.0.11.11.11.11.11.f;250,6,0,5,2,2.4.0.11.11.11.11.11.f;251,6,0,5,2,6.9.0.11.11.11.11.11.f;252,6,0,5,3,a.0.11.11.11.11.11.f;253,6,0,5,2,2.4.0.11.11.a.a.4.4.8.8;254,6,0,5,2,10.10.10.1e.11.11.11.11.1e.10.10;255,6,0,5,3,a.0.11.11.a.a.4.4.8.8]])

_G.FontLib = FontLib
return FontLib
