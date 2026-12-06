# Gorilla Move multiplayer

1. Install Node 18+ (no npm packages needed).
2. In this folder run:  node server.js   (PORT=3000 node server.js to change the port)
3. Open http://localhost:8080 on a computer to preview.

## Playing in a Quest headset
WebXR needs https, so the page must be served over a secure address:
- Quick: run a tunnel, for example `cloudflared tunnel --url http://localhost:8080`
  (or ngrok http 8080), then open the https address it prints in the Quest browser.
- Or host this folder on any Node host with TLS (Render, Fly.io, Railway). They set PORT for you.

Everyone who enters the same room code ends up in the same room (up to 10 players).
One player is "it" (red hands). Touch another player's head or chest with a hand to tag them.
Other players only see you once you are in VR.

If the page is hosted somewhere else than the server, open it with ?server=wss://your-server/ws
